"""Gate 8: Fork-safe interrupt reset, signal/producer separation, atomic will protocol,
3-state exit cleanup, and shared CAS lock helper."""
from __future__ import annotations

import pathlib
import re


def check_fork_signal_will_and_exit_invariants(root: pathlib.Path) -> list[str]:
    """Gate 8:
    - Fork child in lib/os_io.c calls ___reset_all_interrupt_handling_after_fork (no heartbeat_mut).
    - lib/os_setup.c signal handlers call ___raise_interrupt_from_signal* while ordinary
      ___raise_interrupt_pstate retains ___SHARED_MEMORY_BARRIER.
    - lib/_kernel.scm uses atomic ##will-action-load-acquire / ##will-testator-exchange!,
      3-state ##exit-cleanup waiting for 'done, and shared ##with-cas-lock.
    """
    errors: list[str] = []

    os_io_c = root / "lib" / "os_io.c"
    if os_io_c.exists():
        txt = os_io_c.read_text(encoding="utf-8", errors="ignore")
        m_fork = re.search(r"if\s*\(\s*pid\s*==\s*0\s*\)", txt)
        if m_fork:
            body = txt[m_fork.start() : m_fork.start() + 500]
            if "___cleanup_all_interrupt_handling" in body:
                errors.append(
                    "FORK-LOCK: lib/os_io.c fork child calls ___cleanup_all_interrupt_handling "
                    "(deadlocks on heartbeat_mut); use ___reset_all_interrupt_handling_after_fork"
                )

    os_setup_c = root / "lib" / "os_setup.c"
    if os_setup_c.exists():
        txt = os_setup_c.read_text(encoding="utf-8", errors="ignore")
        for fn in ("heartbeat_intr", "user_intr", "terminate_intr"):
            m_fn = re.search(rf"___HIDDEN\s+void\s+{fn}\b", txt)
            if m_fn:
                body = txt[m_fn.start() : m_fn.start() + 300]
                if "___raise_interrupt_from_signal" not in body:
                    errors.append(
                        f"SIG-INTR-SEP: lib/os_setup.c {fn} must call ___raise_interrupt_from_signal* "
                        "instead of ordinary ___raise_interrupt*"
                    )

    setup_c = root / "lib" / "setup.c"
    if setup_c.exists():
        txt = setup_c.read_text(encoding="utf-8", errors="ignore")
        m_raise = re.search(r"___EXP_FUNC\(void,___raise_interrupt_pstate\)", txt)
        if m_raise:
            body = txt[m_raise.start() : m_raise.start() + 1400]
            if "___SHARED_MEMORY_BARRIER" not in body:
                errors.append(
                    "PROD-INTR-FENCE: lib/setup.c ordinary ___raise_interrupt_pstate must retain "
                    "___SHARED_MEMORY_BARRIER() for Dekker store-load ordering on all configs"
                )

    kernel_scm = root / "lib" / "_kernel.scm"
    if kernel_scm.exists():
        txt = kernel_scm.read_text(encoding="utf-8", errors="ignore")
        m_we = re.search(r"\(define-prim\s+\(##will-execute!\s+will\)", txt)
        if m_we:
            body = txt[m_we.start() : m_we.start() + 900]
            if "##will-action-load-acquire" not in body or "##will-testator-exchange!" not in body:
                errors.append(
                    "WILL-ATOMIC: lib/_kernel.scm ##will-execute! must use ##will-action-load-acquire "
                    "and winner-only ##will-testator-exchange!"
                )
        m_reg = re.search(r"\(define-prim\s+\(##gc-final-will-registry!\)", txt)
        if m_reg:
            body = txt[m_reg.start() : m_reg.start() + 900]
            if "##will-action-load-acquire" not in body:
                errors.append(
                    "WILL-ATOMIC: lib/_kernel.scm ##gc-final-will-registry! must read will action "
                    "via ##will-action-load-acquire"
                )
        m_ex = re.search(r"\(define-prim\s+\(##exit-cleanup\)", txt)
        if m_ex:
            body = txt[m_ex.start() : m_ex.start() + 2400]
            if "'done" not in body:
                errors.append(
                    "EXIT-3STATE: lib/_kernel.scm ##exit-cleanup must distinguish 'done from "
                    "in-progress owner so competing callers wait until cleanup completes"
                )
            if "##mutex-signal-and-condvar-wait!" not in body or "##condvar-signal!" not in body:
                errors.append(
                    "EXIT-NO-SPIN-YIELD: lib/_kernel.scm ##exit-cleanup must block competing callers "
                    "on a condition variable (##mutex-signal-and-condvar-wait! / ##condvar-signal!) "
                    "to prevent priority-inversion livelock"
                )
            if "##thread-yield!" in body:
                errors.append(
                    "EXIT-NO-SPIN-YIELD: lib/_kernel.scm ##exit-cleanup must not spin with ##thread-yield!"
                )
        m_exnc = re.search(r"\(define-prim\s+\(##exit-with-err-code-no-cleanup(?=\s|\))", txt)
        if m_exnc:
            body = txt[m_exnc.start() : m_exnc.start() + 900]
            if "##thread-yield!" in body:
                errors.append(
                    "EXIT-NO-SPIN-YIELD: lib/_kernel.scm ##exit-with-err-code-no-cleanup must block "
                    "losers on a condvar instead of spinning with ##thread-yield!"
                )
        m_abs = re.search(r"\(define\s+\(absorb-child!(?=\s|\))", txt)
        if m_abs:
            body = txt[m_abs.start() : m_abs.start() + 2600]
            if "(##cons (extract-thunk" not in body:
                errors.append(
                    "PROMISE-ABA-TOKEN: lib/_kernel.scm ##force-out-of-line absorb-child! must "
                    "install a freshly allocated (##cons (extract-thunk ...) #f) computation token "
                    "so shared compiled closures never cause CAS ABA"
                )

    return errors
