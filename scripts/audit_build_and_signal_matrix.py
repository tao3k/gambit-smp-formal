#!/usr/bin/env python3
"""
Automated Build-Config, Emulated-Sync Signal-Path, Non-Atomic Compile-Guard,
and Reactor OOM Fault-Injection Gate for gambit-modern-design.

Prevents configuration-matrix, signal-path mutex regression, non-atomic fallback,
and OOM-boundary blind spots from ever re-entering modern-design.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def run(cmd, cwd=None, input_text=None, check=True, env=None):
    return subprocess.run(
        cmd,
        cwd=cwd,
        input=input_text,
        text=True,
        capture_output=True,
        check=check,
        env=env,
    )


def pick_compiler():
    for cand in ("/opt/homebrew/bin/gcc-16", "gcc-16", "gcc", "clang"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No C compiler found in PATH")


def make_env():
    env = os.environ.copy()
    if sys.platform == "darwin":
        env["PATH"] = f"/opt/homebrew/bin:/usr/bin:/bin:{env.get('PATH', '')}"
    return env


def check_configure_conflict(src_dir: Path, env):
    with tempfile.TemporaryDirectory(prefix="gambit_cfg_check_") as td:
        p = run(
            [str(src_dir / "configure"), "--enable-smp", "--disable-multiple-threaded-vms"],
            cwd=td,
            check=False,
            env=env,
        )
        if p.returncode == 0:
            raise AssertionError(
                "FAIL: configure accepted conflicting --enable-smp --disable-multiple-threaded-vms"
            )
        if "--enable-smp requires --enable-multiple-threaded-vms" not in (p.stderr + p.stdout):
            raise AssertionError(
                f"FAIL: configure failed for unexpected reason:\n{p.stderr[-500:]}"
            )
    print("PASS [1/5]: configure rejects --enable-smp --disable-multiple-threaded-vms")


def check_emulated_sync_signal_path(cc: str, src_dir: Path, include_dir: Path, env):
    targets = [
        (
            "setup.c",
            [
                "vm_registry_interrupt",
                "vm_members_raise_interrupt",
                "vm_members_flush",
                "vm_members_deliver_direct",
                "___raise_interrupt_from_signal",
                "___raise_interrupt_from_signal_vmstate",
                "___raise_interrupt_from_signal_pstate",
                "___raise_interrupt_pstate",
                "___vm_work_notify_one",
                "___vm_work_notify_all",
            ],
        ),
        ("os_io.c", ["___device_select_abort", "sigchld_signal_handler"]),
        ("os_tty.c", ["tty_signal_handler"]),
    ]
    forbidden_signal_calls = (
        "___emulated_compare_and_swap",
        "pthread_mutex_lock",
        "pthread_mutex_unlock",
        "waitpid",
        "malloc",
        "free",
    )
    checked = 0
    for fn_file, fns in targets:
        cmd = [
            cc,
            "-E",
            "-DHAVE_CONFIG_H",
            "-I", str(include_dir),
            "-I", str(src_dir / "include"),
            "-I", str(src_dir / "lib"),
            '-D___SYS_TYPE_CPU="arm64"',
            '-D___SYS_TYPE_VENDOR="apple"',
            '-D___SYS_TYPE_OS="darwin"',
            "-D___PRAGMA_GCC_DIAGNOSTIC_IGNORED_UNUSED_VARIABLE=",
            "-U__GCC_HAVE_SYNC_COMPARE_AND_SWAP_4",
            "-U__GCC_HAVE_SYNC_COMPARE_AND_SWAP_8",
            str(src_dir / "lib" / fn_file),
        ]
        p = run(cmd, check=True, env=env)
        out = p.stdout
        for fn in fns:
            m = None
            for cand in re.finditer(rf"\b{fn}\s*\(", out):
                j = cand.end()
                pdepth = 1
                while j < len(out) and pdepth > 0:
                    if out[j] == "(":
                        pdepth += 1
                    elif out[j] == ")":
                        pdepth -= 1
                    j += 1
                tail = out[j:j + 600].lstrip()
                if tail.startswith(";"):
                    continue  # forward declaration
                brace = out.find("{", j, j + 600)
                if brace != -1:
                    m = (cand.start(), brace + 1)
                    break
            if not m:
                raise AssertionError(f"FAIL: {fn} not found in preprocessed {fn_file}")
            i = m[1]
            depth = 1
            while i < len(out) and depth > 0:
                if out[i] == "{":
                    depth += 1
                elif out[i] == "}":
                    depth -= 1
                i += 1
            body = out[m[0]:i]
            for bad in forbidden_signal_calls:
                if re.search(rf"\b{bad}\s*\(", body):
                    raise AssertionError(
                        f"FAIL: {fn_file}:{fn} calls forbidden {bad}() in emulated-sync signal path!"
                    )
            if fn in ("___raise_interrupt_pstate", "___raise_interrupt_from_signal_pstate"):
                if "___vm_work_notify_all" in body:
                    raise AssertionError(
                        f"FAIL: {fn_file}:{fn} duplicates ___vm_work_notify_all!"
                    )
            checked += 1
    print(f"PASS [2/5]: transitive emulated-sync signal/wakeup paths ({checked} functions) strictly lock/mutex-free")


def check_heap_slot_publication_hygiene(src_dir: Path):
    """
    Whole-codebase adversarial forbid-scan: ensures no mutator macro or C
    runtime helper reintroduces raw ___GC_WRITE_BARRIER + ___WORD_STORE_RELAXED
    pairs (missing ARM64 release publication) or plain non-atomic assignments to
    concurrently SATB-scanned runtime fields.
    """
    violations = []
    scan_dirs = [src_dir / "include" / "_gambit", src_dir / "lib"]
    wb_relaxed = re.compile(
        r"___GC_WRITE_BARRIER(?:_ALWAYS)?\s*\([^\n]*\)\s*;?\s*\\?\n\s*___WORD_STORE_RELAXED\s*\("
    )
    plain_runtime_field = re.compile(
        r"(?:___PORT_\w+_FIELD|"
        r"___PROCESSOR_INTERRUPTS_(?:HEAD|TAIL)_FIELD|"
        r"___GCHASHTABLE_(?:COUNT|FREE)_FIELD)\s*\([^;]*\)\s*=(?!=)"
    )
    for root in scan_dirs:
        if not root.exists():
            continue
        for p in sorted(root.rglob("*")):
            if p.suffix not in (".h", ".in", ".c", ".inc", ".scm"):
                continue
            if p.parent == src_dir / "lib" and p.suffix == ".c" and p.name.startswith("_"):
                continue
            if p.name == "memory_state.h.in":
                continue
            txt = p.read_text(errors="ignore")
            rel = p.relative_to(src_dir)
            for m in wb_relaxed.finditer(txt):
                ln = txt.count("\n", 0, m.start()) + 1
                violations.append(f"{rel}:{ln}: raw ___GC_WRITE_BARRIER + ___WORD_STORE_RELAXED (use ___GC_STORE_SLOT)")
            for idx, line in enumerate(txt.splitlines(), 1):
                if plain_runtime_field.search(line):
                    violations.append(f"{rel}:{idx}: plain non-atomic write to SATB-scanned runtime field: {line.strip()}")
    if violations:
        raise AssertionError("FAIL: heap-slot publication hygiene violations:\n  " + "\n  ".join(violations))
    print("PASS [5/5]: whole-codebase heap-slot release-publication & SATB-atomicity forbid-scan clean (0 violations)")


def check_non_atomic_compile_guard(cc: str, src_dir: Path, env):
    prologue = src_dir / "lib" / "_conc" / "prologue.h"
    undef_atomics = [
        "-U__ATOMIC_ACQ_REL",
        "-U__ATOMIC_ACQUIRE",
        "-U__ATOMIC_RELEASE",
        "-U__ATOMIC_SEQ_CST",
        "-U__GCC_HAVE_SYNC_COMPARE_AND_SWAP_4",
        "-U__GCC_HAVE_SYNC_COMPARE_AND_SWAP_8",
    ]
    base_code = (
        "#include <stdint.h>\n"
        "#define ___VOLATILE volatile\n"
        "#define ___CPU_RELAX() ((void)0)\n"
        "#define ___CAST(t, x) ((t)(x))\n"
    )
    for flag in ("___MULTIPLE_THREADED_VMS", "___MULTIPLE_VMS"):
        code = base_code + f"#define {flag}\n#include \"{prologue}\"\n"
        p = run([cc, "-x", "c", "-fsyntax-only", *undef_atomics, "-"], input_text=code, check=False, env=env)
        if p.returncode == 0 or "#error" not in p.stderr:
            raise AssertionError(
                f"FAIL: non-atomic concurrent build ({flag}) was not rejected with #error!\n{p.stderr}"
            )
    st_code = (
        base_code
        + f"#define ___SINGLE_THREADED_VMS\n#include \"{prologue}\"\n"
        + "int ok(void) { intptr_t x = 1; return (int)___conc_intptr_cas_acq_rel(&x, 1, 2); }\n"
    )
    p = run([cc, "-x", "c", "-fsyntax-only", *undef_atomics, "-"], input_text=st_code, check=False, env=env)
    if p.returncode != 0:
        raise AssertionError(f"FAIL: single-threaded fallback failed to compile:\n{p.stderr}")
    print("PASS [3/5]: concurrent non-atomic builds rejected with #error; single-threaded fallback clean")


def check_reactor_oom_fault_injection(cc: str, formal_dir: Path, env):
    harness = formal_dir / "modern-design" / "io-reactor" / "test_reactor_oom_fault_injection.c"
    with tempfile.TemporaryDirectory(prefix="reactor_oom_") as td:
        exe = Path(td) / "test_reactor_oom"
        run([cc, "-O2", "-Wall", "-Wextra", "-Werror", str(harness), "-o", str(exe)], check=True, env=env)
        p = run([str(exe)], check=True, env=env)
        if "REACTOR_OOM_FAULT_INJECTION_PASS" not in p.stdout:
            raise AssertionError(f"Unexpected harness output: {p.stdout}")
        print(f"PASS [4/5]: {p.stdout.strip()}")


def main():
    formal_dir = Path(__file__).resolve().parent.parent
    script_dir = str(Path(__file__).resolve().parent)
    if script_dir not in sys.path:
        sys.path.insert(0, script_dir)
    import source_target_resolver

    if len(sys.argv) > 1:
        src_dir = Path(sys.argv[1]).resolve()
    else:
        src_dir = source_target_resolver.resolve_source_target().root_path
    include_dir = (Path(sys.argv[2]) if len(sys.argv) > 2 else src_dir / "include").resolve()

    env = make_env()
    cc = pick_compiler()
    print(f"Using compiler: {cc}")
    check_configure_conflict(src_dir, env)
    check_emulated_sync_signal_path(cc, src_dir, include_dir, env)
    check_non_atomic_compile_guard(cc, src_dir, env)
    check_reactor_oom_fault_injection(cc, formal_dir, env)
    check_heap_slot_publication_hygiene(src_dir)
    print("BUILD_AND_SIGNAL_MATRIX_AUDIT_OK")


if __name__ == "__main__":
    main()
