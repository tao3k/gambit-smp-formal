#!/usr/bin/env python3
"""
Mechanical SMP static invariant auditor for Gambit C and Scheme sources.

Closes structural formal-verification gaps that abstract models alone can miss:
  1. Universal-target isolation: every `##c-code` in shared `lib/gambit/**/*.scm`
     library modules MUST be guarded inside `(macro-case-target ((c C) ...) ...)`.
  2. Signal-handler async-signal safety:
     - `sigchld_signal_handler` (`lib/os_io.c`) MUST NOT call `waitpid(-1`,
       `___waitpid_no_EINTR(-1`, `___COMPARE_AND_SWAP_WORD`, `___MUTEX_LOCK`,
       or `___SHARED_MEMORY_BARRIER`.
     - `___raise_interrupt_pstate` (`lib/setup.c`) MUST NOT call raw
       `___SHARED_MEMORY_BARRIER` or `___WORD_STORE_RELEASE` directly (must use
       `___SIGNAL_SAFE_MEMORY_BARRIER` / `___SIGNAL_SAFE_WORD_STORE_RELEASE`
       because emulated-sync builds acquire a hashed pthread mutex).
  3. C-lock GC-safepoint freedom: no C lock critical section (`shell_environ_lock`,
     `device_group_lock`, `device_process_status_lock`, `GLOBAL_MEM_LOCK`) in
     `lib/*.c` may call GC-capable Scheme object allocators (`_to_SCMOBJ`,
     `___alloc_scmobj`, `___make_pair`, `___garbage_collect`).

Includes `--self-test` verifying that injected violations for all 3 gates are
deterministically caught.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys
import tempfile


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
    m = pat.search(source)
    if not m:
        # Fallback for plain ANSI/K&R header without ___P
        pat2 = re.compile(rf"\b{re.escape(func_name)}\b[^{{;]*\{{", re.MULTILINE)
        m = pat2.search(source)
        if not m:
            raise ValueError(f"Could not locate C function {func_name}")
    brace_start = source.find("{", m.start())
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


def check_universal_target_c_code(root: pathlib.Path) -> list[str]:
    """Gate 1: No unguarded `##c-code` in universal Scheme libraries outside macro-case-target."""
    errors: list[str] = []
    lib_dir = root / "lib"
    if not lib_dir.is_dir():
        return [f"Missing directory: {lib_dir}"]

    targets: list[pathlib.Path] = []
    gambit_lib = lib_dir / "gambit"
    if gambit_lib.is_dir():
        targets.extend(sorted(gambit_lib.rglob("*.scm")))
    for core_scm in ("_kernel.scm", "_thread.scm", "_system.scm", "_std.scm"):
        p = lib_dir / core_scm
        if p.is_file():
            targets.append(p)

    for scm in targets:
        raw = scm.read_text(encoding="utf-8", errors="replace")
        if "##c-code" not in raw:
            continue
        cleaned = strip_scm_comments_and_strings(raw)
        # Walk S-expression paren stack tracking whether we are inside (macro-case-target ((c C) ...))
        stack: list[str] = []
        current_define_prim = ""
        i = 0
        n = len(cleaned)
        line = 1
        while i < n:
            ch = cleaned[i]
            if ch == "\n":
                line += 1
                i += 1
            elif ch == "(":
                j = i + 1
                while j < n and cleaned[j] in " \t\r\n":
                    j += 1
                k = j
                while k < n and cleaned[k] not in " \t\r\n()":
                    k += 1
                head = cleaned[j:k]
                if len(stack) == 0 and head == "define-prim":
                    # Capture top-level primitive name: (define-prim (NAME ...) ...)
                    p2 = cleaned.find("(", k)
                    if p2 >= 0:
                        m2 = re.match(r"\s*([^\s()]+)", cleaned[p2 + 1 :])
                        current_define_prim = m2.group(1) if m2 else ""
                stack.append(head)
                if head == "##c-code" and "macro-case-target" not in stack:
                    # Upstream Gambit's `define-prim (##make-structure ...)` in _kernel.scm
                    # is overridden by the universal backend's target primitive table.
                    if not (scm.name == "_kernel.scm" and current_define_prim == "##make-structure"):
                        rel = scm.relative_to(root)
                        errors.append(
                            f"[UNIVERSAL-TARGET] Unguarded ##c-code outside macro-case-target at {rel}:{line}"
                        )
                i += 1
            elif ch == ")":
                if stack:
                    stack.pop()
                    if not stack:
                        current_define_prim = ""
                i += 1
            else:
                i += 1
    return errors


def check_signal_handler_async_safety(root: pathlib.Path) -> list[str]:
    """Gate 2: Signal-reachable C routines must never invoke mutex/emulated-sync or waitpid(-1)."""
    errors: list[str] = []

    os_io = root / "lib" / "os_io.c"
    if not os_io.is_file():
        return [f"Missing file: {os_io}"]
    body_sigchld = strip_c_comments(
        extract_c_function_body(os_io.read_text(encoding="utf-8", errors="replace"), "sigchld_signal_handler")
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
    body_raise = strip_c_comments(
        extract_c_function_body(setup_c.read_text(encoding="utf-8", errors="replace"), "___raise_interrupt_pstate")
    )
    forbidden_raise = [
        (r"\b___SHARED_MEMORY_BARRIER\b", "must use ___SIGNAL_SAFE_MEMORY_BARRIER"),
        (r"\b___WORD_STORE_RELEASE\b", "must use ___SIGNAL_SAFE_WORD_STORE_RELEASE"),
        (r"\b___MUTEX_LOCK\b", "mutex lock in signal-reachable interrupt raiser"),
    ]
    for rx, reason in forbidden_raise:
        if re.search(rx, body_raise):
            errors.append(f"[SIGNAL-SAFE] ___raise_interrupt_pstate violates async-signal safety: {reason}")
    if "___SIGNAL_SAFE_MEMORY_BARRIER" not in body_raise:
        errors.append("[SIGNAL-SAFE] ___raise_interrupt_pstate missing ___SIGNAL_SAFE_MEMORY_BARRIER")

    os_tty = root / "lib" / "os_tty.c"
    if os_tty.is_file():
        body_tty_sig = strip_c_comments(
            extract_c_function_body(os_tty.read_text(encoding="utf-8", errors="replace"), "tty_signal_handler")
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
        src = strip_c_comments(p.read_text(encoding="utf-8", errors="replace"))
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
        src = strip_c_comments(p.read_text(encoding="utf-8", errors="replace"))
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


def run_all_gates(root: pathlib.Path) -> list[str]:
    errors: list[str] = []
    errors.extend(check_universal_target_c_code(root))
    errors.extend(check_signal_handler_async_safety(root))
    errors.extend(check_c_locks_no_gc_safepoint(root))
    errors.extend(check_mutex_unlock_before_destroy(root))
    errors.extend(check_scheduler_deq_and_start_on_invariants(root))
    return errors


def check_scheduler_deq_and_start_on_invariants(root: pathlib.Path) -> list[str]:
    """Gate 5: Intrusive define-deq remove! self-reset + wake-up-one-processor atomic
    head removal + ##thread-start-on! target processor run-queue lock."""
    errors: list[str] = []

    thread_hdr = root / "lib" / "_thread#.scm"
    if thread_hdr.exists():
        txt = thread_hdr.read_text(encoding="utf-8", errors="ignore")
        deq_matches = list(re.finditer(r"\(##define-macro\s+\(define-deq\b", txt))
        if not deq_matches:
            errors.append("SCHED-DEQ: lib/_thread#.scm missing define-deq macro")
        for idx, m in enumerate(deq_matches, 1):
            window = txt[m.start() : m.start() + 2600]
            rem_m = re.search(r"\(##define-macro\s+\(,remove!\s+item\)", window)
            if not rem_m:
                errors.append(f"SCHED-DEQ: define-deq #{idx} missing ,remove! macro")
                continue
            rem_body = window[rem_m.start() : rem_m.start() + 700]
            if "(,',next-set! item item)" not in rem_body or "(,',prev-set! item item)" not in rem_body:
                errors.append(
                    f"SCHED-DEQ: lib/_thread#.scm define-deq #{idx} ,remove! does not self-reset "
                    f"item.next and item.prev to item (stale links corrupt vm.processor-deq)"
                )

    thread_scm = root / "lib" / "_thread.scm"
    if thread_scm.exists():
        txt = thread_scm.read_text(encoding="utf-8", errors="ignore")
        w_m = re.search(r"\(define-prim\s+\(##wake-up-one-processor\)", txt)
        if w_m:
            w_body = txt[w_m.start() : w_m.start() + 650]
            if "macro-processor-deq-remove!" not in w_body or "##wait-abort-no-remove!" not in w_body:
                errors.append(
                    "SCHED-WAKEUP: lib/_thread.scm ##wake-up-one-processor must atomically "
                    "remove processor under macro-lock-current-vm! and call ##wait-abort-no-remove!"
                )
        s_m = re.search(r"\(define-prim\s+\(##thread-start-on!\s+id\s+thread\)", txt)
        if s_m:
            s_body = txt[s_m.start() : s_m.start() + 450]
            lock_pos = s_body.find("macro-lock-processor!")
            ins_pos = s_body.find("##btq-insert!")
            unlock_pos = s_body.find("macro-unlock-processor!")
            if lock_pos < 0 or ins_pos < 0 or unlock_pos < 0 or not (lock_pos < ins_pos < unlock_pos):
                errors.append(
                    "SCHED-START-ON: lib/_thread.scm ##thread-start-on! must hold "
                    "macro-lock-processor! p around (##btq-insert! p thread)"
                )

    return errors


def run_self_tests() -> None:
    print("=== [SELF-TEST] Mechanical SMP Static Invariant Gates ===")
    with tempfile.TemporaryDirectory(prefix="smp_static_selftest_") as td:
        base = pathlib.Path(td)
        (base / "lib" / "gambit" / "vector").mkdir(parents=True)
        (base / "lib").mkdir(exist_ok=True)

        # Clean baseline fixture
        (base / "lib" / "gambit" / "vector" / "vector.scm").write_text(
            '(define (v x) (macro-case-target ((c C) (##c-code "___RESULT=___ARG1;" x)) (else x)))\n',
            encoding="utf-8",
        )
        (base / "lib" / "os_io.c").write_text(
            "___HIDDEN void sigchld_signal_handler ___P((int sig),(sig) int sig;)\n"
            "{\n  sigchld_pending = 1;\n}\n"
            "void f(void) {\n  device_group_lock(g);\n  g->list = 0;\n  device_group_unlock(g);\n}\n",
            encoding="utf-8",
        )
        (base / "lib" / "setup.c").write_text(
            "___EXP_FUNC(void,___raise_interrupt_pstate) ___P((int a),(a) int a;)\n"
            "{\n  ___SIGNAL_SAFE_WORD_STORE_RELEASE(&x, 1);\n  ___SIGNAL_SAFE_MEMORY_BARRIER();\n}\n",
            encoding="utf-8",
        )
        (base / "lib" / "os_shell.c").write_text(
            "void g(void) {\n  shell_environ_lock();\n  x = 1;\n  shell_environ_unlock();\n"
            "  ___NONNULLCHARSTRINGLIST_to_SCMOBJ(ps, snap, &r, 0);\n}\n",
            encoding="utf-8",
        )
        (base / "lib" / "mem.c").write_text(
            "void h(void) {\n  GLOBAL_MEM_LOCK();\n  c++;\n  GLOBAL_MEM_UNLOCK();\n}\n",
            encoding="utf-8",
        )
        (base / "lib" / "os_tty.c").write_text(
            "void tty_signal_handler (int sig)\n{\n"
            "  ___SIGNAL_SAFE_WORD_INC (&___tty_mod.sigwinch_epoch);\n}\n",
            encoding="utf-8",
        )
        (base / "lib" / "os_time.c").write_text("void t(void) {}\n", encoding="utf-8")
        (base / "lib" / "os_files.c").write_text("void f2(void) {}\n", encoding="utf-8")
        (base / "lib" / "os_setup.c").write_text("void s2(void) {}\n", encoding="utf-8")
        (base / "lib" / "_thread#.scm").write_text(
            "(##define-macro (define-deq init! h t remove! e hd tl next next-set! prev prev-set!)\n"
            "  `(begin\n"
            "     (##define-macro (,remove! item)\n"
            "       `(let ((item ,item))\n"
            "          (let ((item-next (,',next item)) (item-prev (,',prev item)))\n"
            "            (,',next-set! item-prev item-next)\n"
            "            (,',prev-set! item-next item-prev)\n"
            "            (,',next-set! item item)\n"
            "            (,',prev-set! item item))))))\n",
            encoding="utf-8",
        )
        (base / "lib" / "_thread.scm").write_text(
            "(define-prim (##wake-up-one-processor)\n"
            "  (macro-lock-current-vm!)\n"
            "  (let ((processor (macro-processor-deq-head (macro-current-vm))))\n"
            "    (if (##not (##eq? processor (macro-current-vm)))\n"
            "        (begin (macro-processor-deq-remove! processor)\n"
            "               (macro-unlock-current-vm!)\n"
            "               (##wait-abort-no-remove! processor) #t)\n"
            "        (begin (macro-unlock-current-vm!) #f))))\n"
            "(define-prim (##thread-start-on! id thread)\n"
            "  (let ((p (##processor id)))\n"
            "    (macro-lock-processor! p)\n"
            "    (##btq-insert! p thread)\n"
            "    (macro-unlock-processor! p)\n"
            "    (##wait-abort! p) thread))\n",
            encoding="utf-8",
        )

        baseline_errs = run_all_gates(base)
        assert not baseline_errs, f"Clean self-test fixture failed: {baseline_errs}"

        # Self-test 1: unguarded ##c-code in lib/gambit/vector/vector.scm
        vec_p = base / "lib" / "gambit" / "vector" / "vector.scm"
        orig_vec = vec_p.read_text(encoding="utf-8")
        vec_p.write_text('(define (v x) (##c-code "___RESULT=___ARG1;" x))\n', encoding="utf-8")
        e1 = check_universal_target_c_code(base)
        assert any("UNIVERSAL-TARGET" in e for e in e1), "Self-test 1 failed to catch unguarded ##c-code"
        vec_p.write_text(orig_vec, encoding="utf-8")
        print("PASS [SELF-TEST 1]: Caught unguarded ##c-code outside macro-case-target")

        # Self-test 2a: waitpid(-1) in sigchld_signal_handler
        io_p = base / "lib" / "os_io.c"
        orig_io = io_p.read_text(encoding="utf-8")
        io_p.write_text(
            "___HIDDEN void sigchld_signal_handler ___P((int sig),(sig) int sig;)\n"
            "{\n  ___waitpid_no_EINTR(-1, &st, WNOHANG);\n  ___COMPARE_AND_SWAP_WORD(&l, 0, 1);\n}\n",
            encoding="utf-8",
        )
        e2a = check_signal_handler_async_safety(base)
        assert len(e2a) >= 2, f"Self-test 2a failed to catch waitpid(-1) + CAS in SIGCHLD: {e2a}"
        io_p.write_text(orig_io, encoding="utf-8")
        print("PASS [SELF-TEST 2a]: Caught waitpid(-1) and CAS inside sigchld_signal_handler")

        # Self-test 2b: raw ___SHARED_MEMORY_BARRIER in ___raise_interrupt_pstate
        setup_p = base / "lib" / "setup.c"
        orig_setup = setup_p.read_text(encoding="utf-8")
        setup_p.write_text(
            "___EXP_FUNC(void,___raise_interrupt_pstate) ___P((int a),(a) int a;)\n"
            "{\n  ___WORD_STORE_RELEASE(&x, 1);\n  ___SHARED_MEMORY_BARRIER();\n}\n",
            encoding="utf-8",
        )
        e2b = check_signal_handler_async_safety(base)
        assert any("SIGNAL-SAFE" in e for e in e2b), f"Self-test 2b failed: {e2b}"
        setup_p.write_text(orig_setup, encoding="utf-8")
        print("PASS [SELF-TEST 2b]: Caught non-signal-safe barrier/store-release in ___raise_interrupt_pstate")

        # Self-test 2c: unsafe mode_save_stack walk / direct mode_restore in tty_signal_handler
        tty_p = base / "lib" / "os_tty.c"
        orig_tty = tty_p.read_text(encoding="utf-8")
        tty_p.write_text(
            "void tty_signal_handler (int sig)\n{\n"
            "  ___device_tty *p = ___tty_mod.mode_save_stack;\n"
            "  ___device_tty_mode_restore (NULL, 0);\n}\n",
            encoding="utf-8",
        )
        e2c = check_signal_handler_async_safety(base)
        assert len(e2c) >= 2, f"Self-test 2c failed to catch unsafe tty_signal_handler: {e2c}"
        tty_p.write_text(orig_tty, encoding="utf-8")
        print("PASS [SELF-TEST 2c]: Caught mode_save_stack walk and direct mode_restore in tty_signal_handler")

        # Self-test 3: ___NONNULLCHARSTRINGLIST_to_SCMOBJ inside shell_environ_lock()
        sh_p = base / "lib" / "os_shell.c"
        orig_sh = sh_p.read_text(encoding="utf-8")
        sh_p.write_text(
            "void g(void) {\n  shell_environ_lock();\n"
            "  ___NONNULLCHARSTRINGLIST_to_SCMOBJ(ps, environ, &r, 0);\n"
            "  shell_environ_unlock();\n}\n",
            encoding="utf-8",
        )
        e3 = check_c_locks_no_gc_safepoint(base)
        assert any("LOCK-GC-ORDER" in e for e in e3), f"Self-test 3 failed: {e3}"
        sh_p.write_text(orig_sh, encoding="utf-8")
        print("PASS [SELF-TEST 3a]: Caught GC-capable *_to_SCMOBJ inside held C lock wrapper")

        # Self-test 3b: generic ___MUTEX_LOCK held across ___in_addr_to_SCMOBJ in any lib/*.c
        os_setup_p = base / "lib" / "os_setup.c"
        orig_os_setup = os_setup_p.read_text(encoding="utf-8")
        os_setup_p.write_text(
            "void host(void) {\n  ___MUTEX_LOCK(os_db_locks.host_info_mut);\n"
            "  x = ___in_addr_to_SCMOBJ(&addr4, 0);\n"
            "  ___MUTEX_UNLOCK(os_db_locks.host_info_mut);\n}\n",
            encoding="utf-8",
        )
        e3b = check_c_locks_no_gc_safepoint(base)
        assert any("LOCK-GC-ORDER" in e for e in e3b), f"Self-test 3b failed: {e3b}"
        os_setup_p.write_text(orig_os_setup, encoding="utf-8")
        print("PASS [SELF-TEST 3b]: Caught GC-capable ___in_addr_to_SCMOBJ inside generic ___MUTEX_LOCK")

        # Self-test 4: ___MUTEX_DESTROY while mutex is still locked
        setup_p = base / "lib" / "setup.c"
        orig_setup2 = setup_p.read_text(encoding="utf-8")
        setup_p.write_text(
            "void cleanup(void) {\n  ___MUTEX_LOCK(g->vm_list_mut);\n"
            "  ___MUTEX_DESTROY(g->vm_list_mut);\n}\n",
            encoding="utf-8",
        )
        e4 = check_mutex_unlock_before_destroy(base)
        assert any("MUTEX-DESTROY-LOCKED" in e for e in e4), f"Self-test 4 failed: {e4}"
        setup_p.write_text(orig_setup2, encoding="utf-8")
        print("PASS [SELF-TEST 4]: Caught ___MUTEX_DESTROY on a still-locked mutex")

        # Self-test 5a: define-deq ,remove! omitting self-reset
        th_hdr = base / "lib" / "_thread#.scm"
        orig_th_hdr = th_hdr.read_text(encoding="utf-8")
        th_hdr.write_text(
            "(##define-macro (define-deq init! h t remove! e hd tl next next-set! prev prev-set!)\n"
            "  `(begin\n"
            "     (##define-macro (,remove! item)\n"
            "       `(let ((item ,item))\n"
            "          (let ((item-next (,',next item)) (item-prev (,',prev item)))\n"
            "            (,',next-set! item-prev item-next)\n"
            "            (,',prev-set! item-next item-prev))))))\n",
            encoding="utf-8",
        )
        e5a = check_scheduler_deq_and_start_on_invariants(base)
        assert any("SCHED-DEQ" in e for e in e5a), f"Self-test 5a failed: {e5a}"
        th_hdr.write_text(orig_th_hdr, encoding="utf-8")
        print("PASS [SELF-TEST 5a]: Caught define-deq ,remove! without self-reset")

        # Self-test 5b: ##wake-up-one-processor peeking without atomic pop under VM lock
        th_scm = base / "lib" / "_thread.scm"
        orig_th_scm = th_scm.read_text(encoding="utf-8")
        th_scm.write_text(
            "(define-prim (##wake-up-one-processor)\n"
            "  (macro-lock-current-vm!)\n"
            "  (let ((processor (macro-processor-deq-head (macro-current-vm))))\n"
            "    (macro-unlock-current-vm!)\n"
            "    (##wait-abort! processor)))\n",
            encoding="utf-8",
        )
        e5b = check_scheduler_deq_and_start_on_invariants(base)
        assert any("SCHED-WAKEUP" in e for e in e5b), f"Self-test 5b failed: {e5b}"
        print("PASS [SELF-TEST 5b]: Caught ##wake-up-one-processor TOCTOU peek")

        # Self-test 5c: ##thread-start-on! calling ##btq-insert! without locking p
        th_scm.write_text(
            "(define-prim (##thread-start-on! id thread)\n"
            "  (let ((p (##processor id)))\n"
            "    (##btq-insert! p thread)\n"
            "    (##wait-abort! p) thread))\n",
            encoding="utf-8",
        )
        e5c = check_scheduler_deq_and_start_on_invariants(base)
        assert any("SCHED-START-ON" in e for e in e5c), f"Self-test 5c failed: {e5c}"
        th_scm.write_text(orig_th_scm, encoding="utf-8")
        print("PASS [SELF-TEST 5c]: Caught unlocked ##btq-insert! in ##thread-start-on!")


def main() -> int:
    ap = argparse.ArgumentParser(description="Mechanical SMP static invariant auditor")
    ap.add_argument("--gambit-src", type=pathlib.Path, help="Path to Gambit source tree")
    ap.add_argument("--self-test", action="store_true", help="Run negative self-tests for all 3 static gates")
    args = ap.parse_args()

    if args.self_test:
        run_self_tests()

    if args.gambit_src:
        root = args.gambit_src.resolve()
        print(f"=== [STATIC-AUDIT] Scanning Gambit source tree: {root} ===")
        errors = run_all_gates(root)
        if errors:
            for e in errors:
                print(f"FAIL: {e}", file=sys.stderr)
            return 1
        print("[STATIC-AUDIT-PASS] All 5 mechanical SMP static invariant gates passed (0 violations).")
    elif not args.self_test:
        ap.error("Provide --gambit-src and/or --self-test")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
