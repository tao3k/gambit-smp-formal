"""Gate 9: Atomic ___release_foreign & acquire ##foreign-released?, 3-state lock-free
OpenSSL once-init, synchronized ___os_device_process_fork PID publish & post-publish poll
+ NULL guards, dlerror() NULL guard, and per-device Win32 TTY alt_seq.
"""
from __future__ import annotations

import pathlib
import re


def _extract_c_block(text: str, marker: str, limit: int = 3000) -> str:
    idx = text.find(marker)
    if idx < 0:
        return ""
    return text[idx : idx + limit]


def check_foreign_tls_fork_and_dyn_safety(root: pathlib.Path) -> list[str]:
    errors: list[str] = []

    c_intf = root / "lib" / "c_intf.c"
    if c_intf.exists():
        txt = c_intf.read_text(encoding="utf-8", errors="ignore")
        rel_fn = _extract_c_block(txt, "___EXP_FUNC(___SCMOBJ,___release_foreign)", 1800)
        if rel_fn:
            for tok in (
                "___WORD_LOAD_ACQUIRE",
                "___COMPARE_AND_SWAP_WORD",
                "___WORD_STORE_RELEASE",
                "___FOREIGN_RELEASE_FN_FIELD",
                "___FOREIGN_PTR_FIELD",
            ):
                if tok not in rel_fn:
                    errors.append(
                        f"FOREIGN-RELEASE: lib/c_intf.c ___release_foreign missing `{tok}`"
                    )
            idx_ptr_load = rel_fn.find("___FOREIGN_PTR_FIELD")
            idx_cas = rel_fn.find("___COMPARE_AND_SWAP_WORD")
            idx_ptr_clear = rel_fn.find("___WORD_STORE_RELEASE")
            if not (0 <= idx_ptr_load < idx_cas < idx_ptr_clear):
                errors.append(
                    "FOREIGN-RELEASE: ___release_foreign must load ptr before CAS(release_fn) "
                    "and clear ptr via ___WORD_STORE_RELEASE after winning CAS"
                )

    kernel_scm = root / "lib" / "_kernel.scm"
    if kernel_scm.exists():
        txt = kernel_scm.read_text(encoding="utf-8", errors="ignore")
        frel = _extract_c_block(txt, "(define-prim (##foreign-released?", 400)
        if frel and "___WORD_LOAD_ACQUIRE" not in frel:
            errors.append(
                "FOREIGN-RELEASE: lib/_kernel.scm ##foreign-released? must use ___WORD_LOAD_ACQUIRE"
            )

    os_io = root / "lib" / "os_io.c"
    if os_io.exists():
        txt = os_io.read_text(encoding="utf-8", errors="ignore")
        if "openssl_initialized" in txt:
            if "___HIDDEN ___VOLATILE ___WORD openssl_initialized" not in txt:
                errors.append(
                    "OPENSSL-ONCE: lib/os_io.c openssl_initialized must be `___HIDDEN ___VOLATILE ___WORD`"
                )
            make_tls = _extract_c_block(txt, "___os_make_tls_context", 3500)
            if make_tls:
                for tok in (
                    "___WORD_LOAD_ACQUIRE(&openssl_initialized)",
                    "___COMPARE_AND_SWAP_WORD(&openssl_initialized",
                    "___WORD_STORE_RELEASE(&openssl_initialized, 2)",
                    "___WORD_STORE_RELEASE(&openssl_initialized, 0)",
                ):
                    if tok not in make_tls:
                        errors.append(
                            f"OPENSSL-ONCE: lib/os_io.c ___os_make_tls_context missing `{tok}`"
                        )

        proc_fork = _extract_c_block(txt, "___SCMOBJ ___os_device_process_fork", 2200)
        if proc_fork:
            idx_alloc = proc_fork.find("___NONNULLPOINTER_to_SCMOBJ")
            idx_mask = proc_fork.find("___thread_sigmask (SIG_SETMASK, &all")
            if idx_alloc >= 0 and idx_mask >= 0 and idx_alloc > idx_mask:
                errors.append(
                    "PROC-FORK: ___os_device_process_fork allocates SCMOBJ while all signals are masked"
                )
            for tok in (
                "device_process_status_lock (d)",
                "device_process_status_unlock (d)",
                "device_process_status_poll_no_sweep (d)",
            ):
                if tok not in proc_fork:
                    errors.append(
                        f"PROC-FORK: ___os_device_process_fork missing `{tok}`"
                    )

        for fn_name in ("___os_device_process_signal", "___os_device_process_pid"):
            fn_body = _extract_c_block(txt, f"___SCMOBJ {fn_name}", 900)
            if fn_body and "if (d == NULL)" not in fn_body:
                errors.append(
                    f"PROC-NULL-GUARD: lib/os_io.c {fn_name} missing `if (d == NULL)` guard"
                )

    os_dyn = root / "lib" / "os_dyn.c"
    if os_dyn.exists():
        txt = os_dyn.read_text(encoding="utf-8", errors="ignore")
        if re.search(r"___NONNULLCHARSTRING_to_SCMOBJ\s*\([^;]*dlerror\s*\(\s*\)", txt, re.S):
            errors.append(
                "DLERROR-NULL: lib/os_dyn.c passes dlerror() directly to ___NONNULLCHARSTRING_to_SCMOBJ without NULL guard"
            )

    os_tty = root / "lib" / "os_tty.c"
    os_tty_h = root / "lib" / "os_tty.h"
    if os_tty.exists():
        txt = os_tty.read_text(encoding="utf-8", errors="ignore")
        if "static char alt_seq" in txt:
            errors.append(
                "TTY-ALT-SEQ: lib/os_tty.c uses shared `static char alt_seq`; move to per-device `d->alt_seq`"
            )
    if os_tty_h.exists() and os_tty.exists():
        h_txt = os_tty_h.read_text(encoding="utf-8", errors="ignore")
        c_txt = os_tty.read_text(encoding="utf-8", errors="ignore")
        if "char *key_seq;" in h_txt and ("char alt_seq[3];" not in h_txt or "d->alt_seq" not in c_txt):
            errors.append(
                "TTY-ALT-SEQ: Win32 ___device_tty_struct must declare `char alt_seq[3];` used as `d->alt_seq`"
            )

    return errors
