"""Scheme runtime, scheduler, and device-port/error-formatting static gates (Gates 1, 5, 6)."""
from __future__ import annotations

import pathlib
import re

from .c_gates import strip_scm_comments_and_strings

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


def check_device_port_seek_close_and_reentrant_err_invariants(root: pathlib.Path) -> list[str]:
    """Gate 6: Device-port byte-position port-mutex serialization, close-device condvar wakeup,
    reentrant OS/TLS error formatting, and atomic OpenSSL want_op handling."""
    errors: list[str] = []

    io_scm = root / "lib" / "_io.scm"
    if io_scm.exists():
        txt = io_scm.read_text(encoding="utf-8", errors="ignore")
        m_in = re.search(r"\(define-prim\s+\(##input-port-byte-position\b", txt)
        if m_in:
            body = txt[m_in.start() : m_in.start() + 1400]
            if "macro-port-mutex-lock!" not in body or "macro-port-mutex-unlock!" not in body:
                errors.append(
                    "IO-PORT-SEEK: lib/_io.scm ##input-port-byte-position must hold "
                    "macro-port-mutex-lock! / macro-port-mutex-unlock! across flush and seek"
                )
        m_out = re.search(r"\(define-prim\s+\(##output-port-byte-position\b", txt)
        if m_out:
            body = txt[m_out.start() : m_out.start() + 2200]
            if "macro-port-mutex-lock!" not in body or "macro-port-mutex-unlock!" not in body:
                errors.append(
                    "IO-PORT-SEEK: lib/_io.scm ##output-port-byte-position must hold "
                    "macro-port-mutex-lock! / macro-port-mutex-unlock! across drain recheck and seek"
                )
        m_cls = re.search(r"\(define-prim\s+\(##close-device\b", txt)
        if m_cls:
            body = txt[m_cls.start() : m_cls.start() + 1800]
            if "##condvar-signal-no-reschedule!" not in body:
                errors.append(
                    "IO-PORT-CLOSE: lib/_io.scm ##close-device must broadcast rdevice-condvar / "
                    "wdevice-condvar via ##condvar-signal-no-reschedule! to wake blocked SMP waiters"
                )

    os_base_c = root / "lib" / "os_base.c"
    if os_base_c.exists():
        txt = os_base_c.read_text(encoding="utf-8", errors="ignore")
        if re.search(r"static\s+char\s+buf\s*\[\s*sizeof\s*\(\s*txt\s*\)", txt):
            errors.append(
                "OS-ERR-REENTRANT: lib/os_base.c error_number_to_string uses non-thread-safe static char buf[]"
            )
        if re.search(r"ERR_error_string\s*\([^,]+,\s*NULL\s*\)", txt):
            errors.append(
                "OS-ERR-REENTRANT: lib/os_base.c uses non-thread-safe ERR_error_string(..., NULL); use ERR_error_string_n"
            )
        if re.search(r"static\s+char\s+line_buf\s*\[", txt):
            errors.append(
                "OS-ERR-REENTRANT: lib/os_base.c ___write_console_fallback uses unsynchronized static line_buf[]"
            )

    os_io_c = root / "lib" / "os_io.c"
    if os_io_c.exists():
        txt = os_io_c.read_text(encoding="utf-8", errors="ignore")
        m_sel = re.search(r"(?:___HIDDEN\s+___SCMOBJ|void)\s+___device_tcp_client_select_raw_virt\b", txt)
        if m_sel:
            end_m = re.search(r"___device_tcp_client_release_raw_virt\b", txt[m_sel.start():])
            body = txt[m_sel.start() : m_sel.start() + end_m.start()] if end_m else txt[m_sel.start() : m_sel.start() + 3000]
            if "d->tls != NULL" in body:
                errors.append(
                    "IO-TLS-SELECT: lib/os_io.c ___device_tcp_client_select_raw_virt reads d->tls "
                    "concurrently with close_raw_virt; use atomic want_op instead"
                )

    return errors


def check_cte_trace_and_module_config_invariants(root: pathlib.Path) -> list[str]:
    """Gate 7: Lock-free ##vector-cas! CTE mutation (no in-place tail mutation),
    serialized ##trace/##untrace/##break/##unbreak, serialized module-whitelist/search-order
    RMW, and acquire/release setup_params string pointer publication."""
    errors: list[str] = []

    eval_scm = root / "lib" / "_eval.scm"
    if eval_scm.exists():
        txt = eval_scm.read_text(encoding="utf-8", errors="ignore")
        m_top = re.search(r"\(define\s+\(##cte-top-cte\s+cte\)", txt)
        if m_top:
            body = txt[m_top.start() : m_top.start() + 200]
            if "##vector-ref-acquire" not in body:
                errors.append(
                    "CTE-ACQUIRE-READ: lib/_eval.scm ##cte-top-cte must pair with ##vector-cas! "
                    "using ##vector-ref-acquire instead of plain ##vector-ref"
                )
        m_mut = re.search(r"\(define\s+\(##cte-mutate-top-cte!(?=\s|\))", txt)
        if m_mut:
            body = txt[m_mut.start() : m_mut.start() + 500]
            if "##vector-cas!" not in body:
                errors.append(
                    "CTE-CAS: lib/_eval.scm ##cte-mutate-top-cte! must use lock-free ##vector-cas!"
                )
        m_nodups = re.search(r"\(define\s+\(##top-cte-add-macro-no-dups!(?=\s|\))", txt)
        if m_nodups:
            body = txt[m_nodups.start() : m_nodups.start() + 650]
            if "##cte-parent-cte-set!" in body:
                errors.append(
                    "CTE-IMMUTABLE: lib/_eval.scm ##top-cte-add-macro-no-dups! must not mutate "
                    "parent-cte in place; delegate to immutable ##top-cte-add-macro!"
                )

    repl_scm = root / "lib" / "_repl.scm"
    if repl_scm.exists():
        txt = repl_scm.read_text(encoding="utf-8", errors="ignore")
        for fn in ("##trace", "##untrace", "##break", "##unbreak"):
            m_fn = re.search(rf"\(define-prim\s+\({re.escape(fn)}\s+proc\)", txt)
            if m_fn:
                body = txt[m_fn.start() : m_fn.start() + 900]
                if "##trace-break-mutex" not in body or "##with-mutex" not in body:
                    errors.append(
                        f"REPL-TRACE-LOCK: lib/_repl.scm {fn} must serialize entry-hook and list "
                        "updates under exception-safe (##with-mutex ##trace-break-mutex ...)"
                    )
                if "macro-mutex-lock!" in body:
                    errors.append(
                        f"REPL-TRACE-LOCK: lib/_repl.scm {fn} must not use bare macro-mutex-lock! "
                        "(leaks mutex on synchronous exception); use ##with-mutex"
                    )

    mod_scm = root / "lib" / "_module.scm"
    if mod_scm.exists():
        txt = mod_scm.read_text(encoding="utf-8", errors="ignore")
        for fn in (
            "module-whitelist-reset!",
            "module-whitelist-add!",
            "module-search-order-reset!",
            "module-search-order-add!",
        ):
            m_fn = re.search(rf"\(define-(?:prim&proc|primitive)\s+\({re.escape(fn)}(?=\s|\))", txt)
            if m_fn:
                body = txt[m_fn.start() : m_fn.start() + 800]
                if "##with-module-config-lock" not in body and "##with-mutex" not in body:
                    errors.append(
                        f"MODULE-CFG-LOCK: lib/_module.scm {fn} must serialize read-modify-write "
                        "via exception-safe ##with-module-config-lock / ##with-mutex"
                    )
                if "macro-mutex-lock!" in body:
                    errors.append(
                        f"MODULE-CFG-LOCK: lib/_module.scm {fn} must not use bare macro-mutex-lock! "
                        "(leaks mutex on caught path-conversion exception); use ##with-mutex"
                    )

    setup_c = root / "lib" / "setup.c"
    if setup_c.exists():
        txt = setup_c.read_text(encoding="utf-8", errors="ignore")
        for fn, required_op in (
            ("___get_module_search_order", "___WORD_LOAD_ACQUIRE"),
            ("___set_module_search_order", "___WORD_STORE_RELEASE"),
            ("___get_module_whitelist", "___WORD_LOAD_ACQUIRE"),
            ("___set_module_whitelist", "___WORD_STORE_RELEASE"),
        ):
            m_fn = re.search(rf"___EXP_FUNC\([^,]+,\s*{fn}\)", txt)
            if m_fn:
                body = txt[m_fn.start() : m_fn.start() + 650]
                if required_op not in body:
                    errors.append(
                        f"SETUP-PUB: lib/setup.c {fn} must use {required_op} under SMP"
                    )

    return errors



