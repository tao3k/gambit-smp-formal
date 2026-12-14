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
                "___MUTEX_LOCK(___GSTATE->foreign_ptr_mut",
                "___WORD_STORE_RELEASE",
                "___MUTEX_UNLOCK(___GSTATE->foreign_ptr_mut",
                "___FOREIGN_RELEASE_FN_FIELD",
                "___FOREIGN_PTR_FIELD",
            ):
                if tok not in rel_fn:
                    errors.append(
                        f"FOREIGN-RELEASE: lib/c_intf.c ___release_foreign missing `{tok}`"
                    )
            idx_lock = rel_fn.find("___MUTEX_LOCK(___GSTATE->foreign_ptr_mut")
            idx_ptr_clear = rel_fn.find("___WORD_STORE_RELEASE")
            idx_unlock = rel_fn.find("___MUTEX_UNLOCK(___GSTATE->foreign_ptr_mut")
            idx_call = rel_fn.find("release_fn (ptr)")
            if not (0 <= idx_lock < idx_ptr_clear < idx_unlock < idx_call):
                errors.append(
                    "FOREIGN-RELEASE: ___release_foreign must clear ptr under foreign_ptr_mut "
                    "and unlock foreign_ptr_mut strictly BEFORE invoking release_fn(ptr)"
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
        if "device_borrow_from_foreign" in txt or "___FOREIGN_PTR_FIELD" in txt:
            borrow_fn = (
                _extract_c_block(txt, "___device *___device_borrow_from_foreign", 900)
                or _extract_c_block(txt, "___HIDDEN ___device *device_borrow_from_foreign", 900)
            )
            if not borrow_fn:
                errors.append(
                    "FOREIGN-DEVICE-BORROW: lib/os_io.c missing ___device_borrow_from_foreign helper"
                )
            else:
                for tok in (
                    "___MUTEX_LOCK(___GSTATE->foreign_ptr_mut",
                    "device_add_ref",
                    "___MUTEX_UNLOCK(___GSTATE->foreign_ptr_mut",
                ):
                    if tok not in borrow_fn:
                        errors.append(
                            f"FOREIGN-DEVICE-BORROW: ___device_borrow_from_foreign missing `{tok}`"
                        )
            # Enforce ZERO raw ___FOREIGN_PTR_FIELD dereferences outside ___device_borrow_from_foreign
            borrow_start = txt.find("___device *___device_borrow_from_foreign")
            if borrow_start < 0:
                borrow_start = txt.find("___HIDDEN ___device *device_borrow_from_foreign")
            borrow_end = borrow_start + 700 if borrow_start >= 0 else -1
            for m_fp in re.finditer(r"___FOREIGN_PTR_FIELD\s*\(", txt):
                if not (borrow_start <= m_fp.start() < borrow_end):
                    lineno = txt[: m_fp.start()].count("\n") + 1
                    errors.append(
                        f"FOREIGN-DEVICE-BORROW: lib/os_io.c:{lineno} raw ___FOREIGN_PTR_FIELD "
                        "dereference outside device_borrow_from_foreign risks UAF against ___release_foreign"
                    )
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

        proc_setup_def = _extract_c_block(txt, "___SCMOBJ ___device_process_setup_from_pid", 2400)
        proc_setup_call = _extract_c_block(txt, "e = ___device_process_setup_from_pid", 1200)
        if (proc_setup_def or proc_setup_call) and (
            "device_process_status_poll_no_sweep (d)" not in proc_setup_def
            and "device_process_status_poll_no_sweep (d)" not in proc_setup_call
        ):
            errors.append(
                "PROC-SETUP-REAP: lib/os_io.c ordinary open-process (___device_process_setup_from_pid) "
                "must call device_process_status_poll_no_sweep (d) after registration"
            )

        for fn_name in (
            "___os_device_process_signal",
            "___os_device_process_pid",
            "___os_device_process_status",
        ):
            fn_body = _extract_c_block(txt, f"___SCMOBJ {fn_name}", 1100)
            if fn_body:
                for tok in ("device_borrow_from_foreign", "if (d == NULL)", "___device_release"):
                    if tok not in fn_body:
                        errors.append(
                            f"PROC-NULL-GUARD: lib/os_io.c {fn_name} missing `{tok}`"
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
