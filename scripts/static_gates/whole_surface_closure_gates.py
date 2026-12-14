"""Gate 10: Whole-surface mechanical SMP closure across all hand-written lib/*.c.

Enforces class-level closure across the entire hand-written Gambit C runtime
(`lib/*.c`, excluding generated `lib/_*.c`):
  1. Zero unaudited non-const mutable `static` / `___HIDDEN` globals or buffers.
  2. Zero unaudited non-reentrant libc calls outside verified locked/fallback sites.
  3. Every `fork()` call site resets interrupt handling lock-free in its child branch.
  4. Zero non-atomic `___FOREIGN_PTR`/`___FOREIGN_RELEASE_FN` or runtime
     `h->refcount`/`self->refcount` increments/decrements in SMP builds.
"""
from __future__ import annotations

import pathlib
import re

NON_REENTRANT_LIBC_RE = re.compile(
    r"\b(strerror|strtok|asctime|ctime|gmtime|localtime|readdir|rand|srand|tmpnam|"
    r"gethostbyname|gethostbyaddr|getservbyname|getservbyport|getprotobyname|getprotobynumber|"
    r"getpwnam|getpwuid|getgrnam|getgrgid|getenv|setenv|unsetenv|putenv|dlerror|chdir|getcwd)\s*\("
)

# Audited, verified sites where non-reentrant libc calls are either protected by
# dedicated leaf mutexes (os_db_locks / shell_environ_lock / cwd_mut / dl_list),
# per-handle serialized (readdir on DIR*), NULL-guarded (dlerror), or legacy
# fallback-only (strerror when strerror_r/strerror_s are unavailable).
AUDITED_LIBC_SITES: dict[str, set[str]] = {
    "os_base.c": {"strerror"},
    "os_dyn.c": {"dlerror"},
    "os_files.c": {"getcwd", "chdir"},
    "os_io.c": {"readdir"},
    "os_setup.c": {
        "gethostbyaddr",
        "gethostbyname",
        "getservbyport",
        "getservbyname",
        "getprotobynumber",
        "getprotobyname",
        "getpwuid",
        "getpwnam",
        "getgrgid",
        "getgrnam",
    },
    "os_shell.c": {"getenv", "setenv", "unsetenv", "getcwd", "chdir"},
}

# Audited non-const static/___HIDDEN variables across all hand-written lib/*.c:
# read-only lookup/string tables, verified atomics (`sigchld_pending`,
# `openssl_initialized`), single-init lock-managed globals (`tls_mutex_buf`),
# or deterministic/legacy-OS caches (`clock_ticks_per_sec`, `origin`).
AUDITED_STATIC_VARS: dict[str, set[str]] = {
    "actlog.c": {"distinct_colors"},
    "c_intf.c": {"tbl"},
    "main.c": {
        "default_runtime_options",
        "gambopt_env_name",
        "lc_all_env_var",
        "lc_ctype_env_var",
        "lc_lang_env_var",
        "lc_env_vars",
    },
    "os_base.c": {"lang_env_name", "h_errno_messages", "tls_messages", "c_type_name_table"},
    "os_dyn.c": {"hex_digits", "c_id_prefix", "c_id_suffix"},
    "os_files.c": {"cvar", "cvar1", "tempdir_default", "gambitdir", "procfs_paths_to_try"},
    "os_io.c": {
        "sigchld_pending",
        "buf",
        "openssl_initialized",
        "tls_mutex_buf",
        "___device_timer_table",
        "___device_serial_table",
        "___device_pipe_table",
        "___device_process_table",
        "___device_tcp_client_table",
        "___device_tcp_server_table",
        "___device_udp_table",
        "___device_directory_table",
        "___device_event_queue_table",
        "___device_file_table",
        "___device_raw_table",
    },
    "os_setup.c": {
        "cvar",
        "os_sys_type",
        "os_sys_type_string",
        "configure_command_string",
        "os_obj_extension_string",
        "os_exe_extension_string",
        "os_bat_extension_string",
        "msgs",
    },
    "os_thread.c": {"sysctl_info", "sysconf_info"},
    "os_time.c": {"clock_ticks_per_sec", "origin"},
    "os_tty.c": {
        "term_env_name",
        "dumb_str",
        "emacs_env_name",
        "common_begstr",
        "comint_endstr",
        "eshell_endstr",
        "comint_midstr",
        "eshell_midstr",
        "msg",
        "lineeditor_defseq_common",
        "lineeditor_defseq_map_rubout_to_backspace",
        "lineeditor_defseq_emacs",
        "lineeditor_defseq_widespread",
        "lineeditor_dcap_table",
        "lineeditor_dkey_table",
        "___device_tty_table",
    },
    "setup.c": {"msgs"},
}

STATIC_DECL_RE = re.compile(r"^\s*(?:static|___HIDDEN)\b")
IDENT_BEFORE_EQ_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\])*\s*(?:=|;)")
FORK_CALL_RE = re.compile(r"\bfork\s*\(")
FOREIGN_ASSIGN_RE = re.compile(r"___FOREIGN_(?:PTR|RELEASE_FN)\s*\([^)]*\)\s*=")
UNSAFE_RC_RE = re.compile(r"(?:(?:--|\+\+)\s*(?:h|self)->refcount|(?:h|self)->refcount\s*(?:\+\+|--))")


def _handwritten_c_files(root: pathlib.Path) -> list[pathlib.Path]:
    lib_dir = root / "lib"
    if not lib_dir.is_dir():
        return []
    return sorted(p for p in lib_dir.glob("*.c") if not p.name.startswith("_"))


BLOCK_COMMENT_RE = re.compile(r"/\*.*?\*/", re.DOTALL)
INLINE_BRACE_RE = re.compile(r"\{[^{}]*\}")
FORK_BAD_CHILD_RE = re.compile(
    r"\b(___disable_heartbeat_interrupts|___disable_all_interrupts|___cleanup_all_interrupt_handling|___MUTEX_LOCK)\b"
)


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
            c_path.read_text(encoding="utf-8", errors="replace")
        )
        lines = text.splitlines()
        allowed_libc = AUDITED_LIBC_SITES.get(fname, set())
        allowed_statics = AUDITED_STATIC_VARS.get(fname, set())

        # Track whether we are inside a `___SINGLE_THREADED_VMS` branch
        single_threaded_depth = 0
        branch_stack: list[str] = []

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

            # 1. Whole-surface non-reentrant libc call closure
            for m in NON_REENTRANT_LIBC_RE.finditer(code):
                fn = m.group(1)
                if fn not in allowed_libc:
                    errors.append(
                        f"WHOLE-SURFACE-LIBC: {fname}:{idx} calls non-reentrant '{fn}()' outside audited locked sites"
                    )

            # 2. Whole-surface mutable static / ___HIDDEN variable closure
            if STATIC_DECL_RE.match(code) and "const " not in code and "___CONST " not in code:
                cleaned = INLINE_BRACE_RE.sub("", code)
                if ";" in cleaned or "=" in cleaned:
                    lhs = cleaned.split("=", 1)[0]
                    if "(" not in lhs:
                        m_id = IDENT_BEFORE_EQ_RE.search(cleaned)
                        if m_id:
                            vname = m_id.group(1)
                            if vname not in allowed_statics:
                                errors.append(
                                    f"WHOLE-SURFACE-STATIC: {fname}:{idx} introduces unaudited mutable static '{vname}'"
                                )

            # 3. Whole-surface fork() child lock-free reset closure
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

            # 4. Whole-surface atomic foreign-field & runtime refcount closure (SMP builds)
            if single_threaded_depth == 0:
                if FOREIGN_ASSIGN_RE.search(code):
                    errors.append(
                        f"WHOLE-SURFACE-ATOMIC: {fname}:{idx} mutates ___FOREIGN_PTR/RELEASE_FN non-atomically in SMP path"
                    )
                if UNSAFE_RC_RE.search(code):
                    errors.append(
                        f"WHOLE-SURFACE-ATOMIC: {fname}:{idx} mutates h->refcount/self->refcount non-atomically in SMP path"
                    )

    return errors
