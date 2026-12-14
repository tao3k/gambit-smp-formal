#!/usr/bin/env python3
"""Source-Bound Code-Level CBMC Verifier.

Extracts VERBATIM production C function bodies from a live Gambit source tree
and symbolically verifies them with CBMC under instrumented Gambit runtime macros.
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import sys
import tempfile
from pathlib import Path

from source_bound_checks import (
    extract_c_function,
    run_cbmc,
    build_proc_intr_harness,
    build_gcht_rehash_harness,
    build_release_rc_harness,
    build_dyn_dl_list_harness,
    build_multivm_mark_globals_harness,
    build_select_add_fd_harness,
    build_device_remove_once_harness,
    build_shell_environ_lock_harness,
    build_os_environ_snapshot_harness,
    build_process_poll_and_sigchld_harness,
    build_tty_signal_and_restore_harness,
    build_cleanup_vm_list_mutex_harness,
    build_device_cleanup_and_group_drain_harness,
    build_os_user_name_leaf_mutex_harness,
    build_vm_resize_rollback_harness,
    build_pstate_sync_and_intr_lifecycle_harness,
    build_setup_params_release_acquire_harness,
    build_error_number_to_string_r_harness,
    build_signal_and_fork_reset_harness,
    build_foreign_release_and_proc_signal_harness,
    build_tcp_server_close_cas_harness,
)


def verify_source_tree(gambit_src: Path, cbmc_bin: str) -> int:
    setup_c = (gambit_src / "lib" / "setup.c").read_text(encoding="utf-8", errors="replace")
    mem_c = (gambit_src / "lib" / "mem.c").read_text(encoding="utf-8", errors="replace")
    c_intf_c = (gambit_src / "lib" / "c_intf.c").read_text(encoding="utf-8", errors="replace")
    os_io_c = (gambit_src / "lib" / "os_io.c").read_text(encoding="utf-8", errors="replace")
    os_dyn_c = (gambit_src / "lib" / "os_dyn.c").read_text(encoding="utf-8", errors="replace")
    os_shell_c = (gambit_src / "lib" / "os_shell.c").read_text(encoding="utf-8", errors="replace")
    os_tty_c = (gambit_src / "lib" / "os_tty.c").read_text(encoding="utf-8", errors="replace")
    os_setup_c = (gambit_src / "lib" / "os_setup.c").read_text(encoding="utf-8", errors="replace")
    os_base_c = (gambit_src / "lib" / "os_base.c").read_text(encoding="utf-8", errors="replace")
    os_time_c = (gambit_src / "lib" / "os_time.c").read_text(encoding="utf-8", errors="replace")

    proc_intr_fn = extract_c_function(setup_c, r"^___HIDDEN\s+___SCMOBJ\s+service_procedural_interrupts_pstate\b")
    gcht_rehash_fn = extract_c_function(mem_c, r"^___HIDDEN\s+void\s+gc_hash_table_rehash_exclusive\b")
    select_add_fn = extract_c_function(os_io_c, r"^void\s+___device_select_add_fd\b")
    release_rc_dec_fn = extract_c_function(mem_c, r"^int\s+___release_rc_dec\b")
    release_rc_free_fn = extract_c_function(mem_c, r"^void\s+___release_rc_free\b")
    release_rc_fn = extract_c_function(mem_c, r"^___EXP_FUNC\(void,___release_rc\)")
    release_str_list_fn = extract_c_function(c_intf_c, r"^___EXP_FUNC\(void,___release_string_list\)")
    dev_rem_once_fn = extract_c_function(os_io_c, r"^___HIDDEN\s+int\s+device_remove_from_group_once\b")
    dyn_push_fn = extract_c_function(os_dyn_c, r"^___HIDDEN\s+void\s+dyn_dl_list_push\b")
    dyn_take_fn = extract_c_function(os_dyn_c, r"^___HIDDEN\s+___dl_entry\s+\*dyn_dl_list_take_all\b")
    shell_lock_fn = extract_c_function(os_shell_c, r"^___HIDDEN\s+void\s+shell_environ_lock\b")
    shell_unlock_fn = extract_c_function(os_shell_c, r"^___HIDDEN\s+void\s+shell_environ_unlock\b")
    os_environ_fn = extract_c_function(os_shell_c, r"^___SCMOBJ\s+___os_environ\b")
    mark_globals_fn = extract_c_function(mem_c, r"^___HIDDEN\s+void\s+mark_global_variables\b")
    sigchld_fn = extract_c_function(os_io_c, r"^___HIDDEN\s+void\s+sigchld_signal_handler\b")
    proc_poll_no_sweep_fn = extract_c_function(os_io_c, r"^___HIDDEN\s+___SCMOBJ\s+device_process_status_poll_no_sweep\b")
    proc_poll_fn = extract_c_function(os_io_c, r"^___SCMOBJ\s+___device_process_status_poll\b")
    tty_sig_fn = extract_c_function(os_tty_c, r"^void\s+tty_signal_handler\b")
    tty_restore_fn = extract_c_function(os_tty_c, r"^___HIDDEN\s+___SCMOBJ\s+___device_tty_mode_restore_locked\b")
    cleanup_fn = extract_c_function(setup_c, r"^___EXP_FUNC\(void,___cleanup\)")
    dev_cleanup_fn = extract_c_function(os_io_c, r"^___SCMOBJ\s+___device_cleanup\b")
    dev_grp_cleanup_fn = extract_c_function(os_io_c, r"^void\s+___device_group_cleanup\b")
    os_db_strdup_fn = extract_c_function(os_setup_c, r"^___HIDDEN\s+___SCMOBJ\s+os_db_strdup\b")
    os_user_name_fn = extract_c_function(os_setup_c, r"^___SCMOBJ\s+___os_user_name\b")
    vm_resize_fn = extract_c_function(setup_c, r"^___SCMOBJ\s+___vm_resize_pstate\b")
    cleanup_intr_fn = extract_c_function(setup_c, r"^___HIDDEN\s+void\s+cleanup_interrupts_pstate\b")
    cleanup_sync_fn = extract_c_function(setup_c, r"^___HIDDEN\s+void\s+cleanup_sync_op_pstate\b")
    cleanup_pstate_fn = extract_c_function(setup_c, r"^___EXP_FUNC\(void,___cleanup_pstate\)")
    get_so_fn = extract_c_function(setup_c, r"^___EXP_FUNC\(___UCS_2STRING\*,___get_module_search_order\)")
    set_so_fn = extract_c_function(setup_c, r"^___EXP_FUNC\(void,___set_module_search_order\)")
    get_wl_fn = extract_c_function(setup_c, r"^___EXP_FUNC\(___UCS_2STRING\*,___get_module_whitelist\)")
    set_wl_fn = extract_c_function(setup_c, r"^___EXP_FUNC\(void,___set_module_whitelist\)")
    err_num_r_fn = extract_c_function(os_base_c, r"^___HIDDEN\s+char\s+\*error_number_to_string_r\b")
    raise_sig_fn = extract_c_function(setup_c, r"^void\s+___raise_interrupt_from_signal_pstate\b")
    fork_reset_hb_fn = extract_c_function(os_time_c, r"^void\s+___reset_heartbeat_interrupt_handling_after_fork\b")
    release_foreign_fn = extract_c_function(c_intf_c, r"^___EXP_FUNC\(___SCMOBJ,___release_foreign\)")
    borrow_foreign_fn = (
        extract_c_function(os_io_c, r"^___device\s+\*___device_borrow_from_foreign\b")
        + "\n"
        + extract_c_function(os_io_c, r"^___HIDDEN\s+___device\s+\*device_borrow_from_foreign\b")
    )
    proc_signal_fn = extract_c_function(os_io_c, r"^___SCMOBJ\s+___os_device_process_signal\b")
    proc_status_fn = extract_c_function(os_io_c, r"^___SCMOBJ\s+___os_device_process_status\b")

    # Also statically verify SYNC_SEND_MSG holds sync_mut across ___WORD_STORE_RELEASE and ___CONDVAR_SIGNAL,
    # and SYNC_GET_MSG uses ___WORD_LOAD_ACQUIRE.
    send_m = re.search(r"#define\s+SYNC_SEND_MSG\b.*?(?:\n(?![ \t]*\\|\s*do\b|\s*\{|\s*___|\s*\(|\s*\}).*?)", setup_c, re.S)
    send_idx = setup_c.find("#define SYNC_SEND_MSG(")
    send_end = setup_c.find("while (0)", send_idx if send_idx >= 0 else 0)
    send_block = setup_c[send_idx:send_end] if (send_idx >= 0 and send_end > send_idx) else ""
    p_lock = send_block.find("___MUTEX_LOCK")
    p_rel = send_block.find("___WORD_STORE_RELEASE")
    p_sig = send_block.find("___CONDVAR_SIGNAL")
    p_unlock = send_block.find("___MUTEX_UNLOCK")
    if not (0 <= p_lock < p_rel < p_sig < p_unlock):
        print("FAIL: SYNC_SEND_MSG does not order MUTEX_LOCK < WORD_STORE_RELEASE < CONDVAR_SIGNAL < MUTEX_UNLOCK!", file=sys.stderr)
        return 1
    get_idx = setup_c.find("#define SYNC_GET_MSG(")
    get_end = setup_c.find("while (0)", get_idx if get_idx >= 0 else 0)
    get_block = setup_c[get_idx:get_end] if (get_idx >= 0 and get_end > get_idx) else ""
    if "___WORD_LOAD_ACQUIRE" not in get_block:
        print("FAIL: SYNC_GET_MSG does not use ___WORD_LOAD_ACQUIRE!", file=sys.stderr)
        return 1

    # Also statically verify ack-before-drain order in ___service_interrupts_pstate
    svc_intr_fn = extract_c_function(setup_c, r"^___EXP_FUNC\(___SCMOBJ,___service_interrupts_pstate\)")
    pos_clear = svc_intr_fn.find("___INTR_OTHER")
    pos_barrier = svc_intr_fn.find("___SHARED_MEMORY_BARRIER()", pos_clear if pos_clear >= 0 else 0)
    pos_drain = svc_intr_fn.find("service_procedural_interrupts_pstate", pos_barrier if pos_barrier >= 0 else 0)
    if not (0 <= pos_clear < pos_barrier < pos_drain):
        print("FAIL: ___service_interrupts_pstate does not clear INTR_OTHER + barrier before drain!", file=sys.stderr)
        return 1

    base_flags = [
        "--signed-overflow-check",
        "--pointer-check",
        "--bounds-check",
        "--pointer-overflow-check",
        "--unwinding-assertions",
        "--unwind",
        "10",
    ]

    with tempfile.TemporaryDirectory(prefix="cbmc_src_bound_") as tmp:
        tmp_dir = Path(tmp)

        checks = [
            ("service_procedural_interrupts_pstate", build_proc_intr_harness(proc_intr_fn), base_flags),
            ("gc_hash_table_rehash_exclusive", build_gcht_rehash_harness(gcht_rehash_fn, mutate_cas=False), base_flags),
            ("___device_select_add_fd", build_select_add_fd_harness(select_add_fn), base_flags),
            ("___release_rc_and_string_list", build_release_rc_harness(release_rc_dec_fn, release_rc_free_fn, release_rc_fn, release_str_list_fn), base_flags),
            ("device_remove_from_group_once", build_device_remove_once_harness(dev_rem_once_fn), base_flags),
            ("dyn_dl_list_push_and_take_all", build_dyn_dl_list_harness(dyn_push_fn, dyn_take_fn), base_flags),
            ("shell_environ_lock_and_unlock", build_shell_environ_lock_harness(shell_lock_fn, shell_unlock_fn), base_flags),
            ("___os_environ_gc_safe_snapshot", build_os_environ_snapshot_harness(os_environ_fn), base_flags),
            ("mark_global_variables_multivm_snapshot", build_multivm_mark_globals_harness(mark_globals_fn), base_flags),
            ("sigchld_and_process_status_poll", build_process_poll_and_sigchld_harness(sigchld_fn, proc_poll_no_sweep_fn, proc_poll_fn), base_flags),
            ("tty_signal_handler_and_mode_restore_locked", build_tty_signal_and_restore_harness(tty_sig_fn, tty_restore_fn), base_flags),
            ("cleanup_vm_list_mut_unlock_before_destroy", build_cleanup_vm_list_mutex_harness(cleanup_fn), base_flags),
            ("device_cleanup_and_group_drain", build_device_cleanup_and_group_drain_harness(dev_cleanup_fn, dev_grp_cleanup_fn), base_flags),
            ("os_user_name_leaf_mutex_before_gc", build_os_user_name_leaf_mutex_harness(os_db_strdup_fn, os_user_name_fn), base_flags),
            ("vm_resize_pstate_rollback_prefix", build_vm_resize_rollback_harness(vm_resize_fn), base_flags),
            ("pstate_sync_and_intr_cleanup_lifecycle", build_pstate_sync_and_intr_lifecycle_harness(cleanup_intr_fn, cleanup_sync_fn, cleanup_pstate_fn), base_flags),
            ("setup_params_release_acquire_publication", build_setup_params_release_acquire_harness(get_so_fn, set_so_fn, get_wl_fn, set_wl_fn), base_flags),
            ("error_number_to_string_r_reentrant", build_error_number_to_string_r_harness(err_num_r_fn), ["--signed-overflow-check", "--pointer-check", "--bounds-check", "--pointer-overflow-check", "--unwinding-assertions", "--unwind", "24"]),
            ("signal_interrupt_and_fork_heartbeat_reset", build_signal_and_fork_reset_harness(raise_sig_fn, fork_reset_hb_fn), base_flags),
            ("foreign_release_and_process_signal", build_foreign_release_and_proc_signal_harness(release_foreign_fn, borrow_foreign_fn, proc_signal_fn, proc_status_fn), base_flags),
            ("tcp_server_close_atomic_cas", build_tcp_server_close_cas_harness(extract_c_function(os_io_c, "___device_tcp_server_close_virt")), base_flags),
        ]

        for label, harness, flags in checks:
            res = run_cbmc(cbmc_bin, harness, flags, tmp_dir, f"pos_{label}")
            if res.returncode != 0:
                print(f"FAIL [POS]: source-bound CBMC failed for {label}:\n{res.stdout}\n{res.stderr}", file=sys.stderr)
                return 1
            print(f"PASS [POS]: source-bound CBMC verified verbatim {label}")

        # Red-team mutants directly against the verbatim extracted production C code
        mut_proc = proc_intr_fn.replace("return err;", "break;", 1)
        if mut_proc == proc_intr_fn:
            print("FAIL: could not construct double-unlock mutant on service_procedural_interrupts_pstate", file=sys.stderr)
            return 1

        mut_select = re.sub(
            r"if\s*\(fd\s*<\s*0\s*\|\|\s*fd\s*>=\s*___PSTATE->os\.fdset\.size\)\s*return;",
            "/* MUTANT: bounds guard removed */",
            select_add_fn,
            count=1,
        )
        if mut_select == select_add_fn:
            print("FAIL: could not construct OOB mutant on ___device_select_add_fd", file=sys.stderr)
            return 1

        mut_release_rc_free = release_rc_free_fn.replace("GLOBAL_MEM_LOCK();", "/* MUTANT: lock removed */", 1)
        if mut_release_rc_free == release_rc_free_fn:
            print("FAIL: could not construct unlocked-unlink mutant on ___release_rc_free", file=sys.stderr)
            return 1

        mut_dev_rem = dev_rem_once_fn.replace("if (dev->group != dgroup)", "if (0)", 1)
        if mut_dev_rem == dev_rem_once_fn:
            print("FAIL: could not construct double-remove mutant on device_remove_from_group_once", file=sys.stderr)
            return 1

        mut_dyn_push = dyn_push_fn.replace(
            "!= ___CAST(___WORD, head));",
            "== ___CAST(___WORD, head) && 0); ___dyn_mod.dl_list = p;",
            1,
        )
        if mut_dyn_push == dyn_push_fn:
            print("FAIL: could not construct non-atomic push mutant on dyn_dl_list_push", file=sys.stderr)
            return 1

        mut_shell_unlock = shell_unlock_fn.replace("___SHARED_MEMORY_BARRIER();", "/* MUTANT: barrier removed */", 1)
        if mut_shell_unlock == shell_unlock_fn:
            print("FAIL: could not construct missing-barrier mutant on shell_environ_unlock", file=sys.stderr)
            return 1

        mut_os_env = os_environ_fn.replace("shell_environ_unlock ();", "/* MUTANT: lock held across SCMOBJ alloc */", 1)
        if mut_os_env == os_environ_fn:
            print("FAIL: could not construct GC-under-lock mutant on ___os_environ", file=sys.stderr)
            return 1

        mut_mark_glo = mark_globals_fn.replace("___vms->mem.gc_glo_count_", "___GSTATE->mem.glo_list.count", 1)
        if mut_mark_glo == mark_globals_fn:
            print("FAIL: could not construct live-count mutant on mark_global_variables", file=sys.stderr)
            return 1

        mut_sigchld = sigchld_fn.replace(
            "___SIGNAL_SAFE_WORD_STORE_RELEASE (&sigchld_pending, 1);",
            "{ int _st; ___waitpid_no_EINTR(-1, &_st, WNOHANG); ___SIGNAL_SAFE_WORD_STORE_RELEASE (&sigchld_pending, 1); }",
            1,
        )
        if mut_sigchld == sigchld_fn:
            print("FAIL: could not construct waitpid(-1) mutant on sigchld_signal_handler", file=sys.stderr)
            return 1

        mut_tty_restore_null = tty_restore_fn.replace("while (curr != NULL && curr != d)", "while (curr != d)", 1)
        if mut_tty_restore_null == tty_restore_fn:
            print("FAIL: could not construct missing-NULL-guard mutant on ___device_tty_mode_restore_locked", file=sys.stderr)
            return 1

        mut_tty_sigcont = tty_sig_fn.replace(
            "___SIGNAL_SAFE_WORD_INC (&___tty_mod.sigcont_epoch);",
            "___device_tty_mode_restore (NULL, 0);",
            1,
        )
        if mut_tty_sigcont == tty_sig_fn:
            print("FAIL: could not construct direct-restore mutant on tty_signal_handler", file=sys.stderr)
            return 1

        mut_cleanup_locked_destroy = cleanup_fn.replace(
            "___MUTEX_UNLOCK(___GSTATE->vm_list_mut);",
            "/* MUTANT: unlock removed before destroy */",
            1,
        )
        if mut_cleanup_locked_destroy == cleanup_fn:
            print("FAIL: could not construct locked-destroy mutant on ___cleanup", file=sys.stderr)
            return 1

        mut_dev_cleanup_leak = dev_cleanup_fn.replace(
            "if (first_err == ___FIX(___NO_ERR))\n            first_err = e;\n          break;",
            "return e;",
            1,
        )
        if mut_dev_cleanup_leak == dev_cleanup_fn:
            print("FAIL: could not construct early-return leak mutant on ___device_cleanup", file=sys.stderr)
            return 1

        mut_os_uname_gc = os_user_name_fn.replace(
            "___MUTEX_UNLOCK(os_db_locks.user_info_mut);",
            "/* MUTANT: user_info_mut held across ___NONNULLSTRING_to_SCMOBJ */",
            1,
        )
        if mut_os_uname_gc == os_user_name_fn:
            print("FAIL: could not construct lock-across-GC mutant on ___os_user_name", file=sys.stderr)
            return 1

        mut_vm_resize_stale = vm_resize_fn.replace(
            "___cleanup_pstate (___PSTATE_FROM_PROCESSOR_ID(i,___vms));",
            "___cleanup_pstate (ps);",
            1,
        )
        if mut_vm_resize_stale == vm_resize_fn:
            print("FAIL: could not construct stale-ps rollback mutant on ___vm_resize_pstate", file=sys.stderr)
            return 1

        mut_vm_resize_target = vm_resize_fn.replace(
            "___vms->mem.target_processor_count_ = initial;\n\n              BARRIER();",
            "/* MUTANT: target_processor_count_ left stale */\n\n              BARRIER();",
            1,
        )
        if mut_vm_resize_target == vm_resize_fn:
            print("FAIL: could not construct stale-target mutant on ___vm_resize_pstate", file=sys.stderr)
            return 1

        mut_cleanup_sync_nolock = cleanup_sync_fn.replace(
            "___MUTEX_LOCK(___ps->sync_mut);\n  ___MUTEX_UNLOCK(___ps->sync_mut);",
            "/* MUTANT: destroy sync_cv/sync_mut without synchronizing on sync_mut */",
            1,
        )
        if mut_cleanup_sync_nolock == cleanup_sync_fn:
            print("FAIL: could not construct unsynchronized-destroy mutant on cleanup_sync_op_pstate", file=sys.stderr)
            return 1

        mut_cleanup_intr_nodestroy = cleanup_intr_fn.replace(
            "___MUTEX_DESTROY(___ps->procedural_interrupts_mut);",
            "/* MUTANT: leak procedural_interrupts_mut */",
            1,
        )
        if mut_cleanup_intr_nodestroy == cleanup_intr_fn:
            print("FAIL: could not construct leaked-intr-mut mutant on cleanup_interrupts_pstate", file=sys.stderr)
            return 1

        mut_set_so_plain = re.sub(
            r"___WORD_STORE_RELEASE\s*\([^;]+;",
            "___GSTATE->setup_params.module_search_order = module_search_order;",
            set_so_fn,
            count=1,
        )
        if mut_set_so_plain == set_so_fn:
            print("FAIL: could not construct unfenced-store mutant on ___set_module_search_order", file=sys.stderr)
            return 1

        mut_err_num_oob = err_num_r_fn.replace(
            "if (buf_size < sizeof (txt) + 20)",
            "if (0)",
            1,
        )
        if mut_err_num_oob == err_num_r_fn:
            print("FAIL: could not construct missing-bounds-guard mutant on error_number_to_string_r", file=sys.stderr)
            return 1

        mut_raise_sig_locked = raise_sig_fn.replace(
            "___SIGNAL_SAFE_INTERRUPT_REQ",
            "___INTERRUPT_REQ",
            1,
        )
        if mut_raise_sig_locked == raise_sig_fn:
            print("FAIL: could not construct emulated-lock mutant on ___raise_interrupt_from_signal_pstate", file=sys.stderr)
            return 1

        mut_fork_reset_locked = fork_reset_hb_fn.replace(
            "setitimer (HEARTBEAT_ITIMER, &tv, 0);",
            "___MUTEX_LOCK(___time_mod.heartbeat_mut); setitimer (HEARTBEAT_ITIMER, &tv, 0); ___MUTEX_UNLOCK(___time_mod.heartbeat_mut);",
            1,
        )
        if mut_fork_reset_locked == fork_reset_hb_fn:
            print("FAIL: could not construct locked-fork mutant on ___reset_heartbeat_interrupt_handling_after_fork", file=sys.stderr)
            return 1

        mut_foreign_rel_nolock = re.sub(
            r"___MUTEX_LOCK\(___GSTATE->foreign_ptr_mut(?:\[[^\]]+\])?\);",
            "/* MUTANT: foreign_ptr_mut lock removed */",
            release_foreign_fn,
            count=1,
        )
        mut_foreign_rel_nolock = re.sub(
            r"___MUTEX_UNLOCK\(___GSTATE->foreign_ptr_mut(?:\[[^\]]+\])?\);",
            "/* MUTANT: foreign_ptr_mut unlock removed */",
            mut_foreign_rel_nolock,
            count=1,
        )
        if mut_foreign_rel_nolock == release_foreign_fn:
            print("FAIL: could not construct unlocked-release mutant on ___release_foreign", file=sys.stderr)
            return 1

        mut_borrow_no_ref = borrow_foreign_fn.replace(
            "device_add_ref (d);",
            "/* MUTANT: refcount borrow omitted (UAF on concurrent release) */",
            1,
        )
        if mut_borrow_no_ref == borrow_foreign_fn:
            print("FAIL: could not construct missing-refcount-borrow mutant on device_borrow_from_foreign", file=sys.stderr)
            return 1

        mut_proc_sig_nonull = proc_signal_fn.replace(
            "if (d == NULL)\n    return ___FIX(-ESRCH);",
            "/* MUTANT: NULL guard removed */",
            1,
        )
        if mut_proc_sig_nonull == proc_signal_fn:
            print("FAIL: could not construct missing-NULL-guard mutant on ___os_device_process_signal", file=sys.stderr)
            return 1

        tcp_close_fn = extract_c_function(os_io_c, "___device_tcp_server_close_virt")
        mut_tcp_close_swapped_cas = re.sub(
            r"___COMPARE_AND_SWAP_WORD\s*\(\s*&d->base\.read_stage\s*,\s*___STAGE_OPEN\s*,\s*___STAGE_CLOSED\s*\)",
            "___COMPARE_AND_SWAP_WORD (&d->base.read_stage, ___STAGE_CLOSED, ___STAGE_OPEN)",
            tcp_close_fn,
            count=1,
        )
        if mut_tcp_close_swapped_cas == tcp_close_fn:
            print("FAIL: could not construct swapped-CAS mutant on ___device_tcp_server_close_virt", file=sys.stderr)
            return 1

        mutants = [
            ("src_proc_intr_double_unlock", build_proc_intr_harness(mut_proc), base_flags),
            ("src_gcht_cas_bypass", build_gcht_rehash_harness(gcht_rehash_fn, mutate_cas=True), base_flags),
            ("src_select_add_fd_oob", build_select_add_fd_harness(mut_select), base_flags),
            ("src_release_rc_unlocked_unlink", build_release_rc_harness(release_rc_dec_fn, mut_release_rc_free, release_rc_fn, release_str_list_fn), base_flags),
            ("src_device_group_double_remove", build_device_remove_once_harness(mut_dev_rem), base_flags),
            ("src_dyn_dl_list_nonatomic_push", build_dyn_dl_list_harness(mut_dyn_push, dyn_take_fn), base_flags),
            ("src_shell_environ_missing_barrier", build_shell_environ_lock_harness(shell_lock_fn, mut_shell_unlock), base_flags),
            ("src_os_environ_lock_across_gc", build_os_environ_snapshot_harness(mut_os_env), base_flags),
            ("src_multivm_mark_globals_live_count", build_multivm_mark_globals_harness(mut_mark_glo), base_flags),
            ("src_sigchld_waitpid_any_steal", build_process_poll_and_sigchld_harness(mut_sigchld, proc_poll_no_sweep_fn, proc_poll_fn), base_flags),
            ("src_tty_restore_missing_null_guard", build_tty_signal_and_restore_harness(tty_sig_fn, mut_tty_restore_null), base_flags),
            ("src_tty_sigcont_direct_restore", build_tty_signal_and_restore_harness(mut_tty_sigcont, tty_restore_fn), base_flags),
            ("src_vm_list_destroy_while_locked", build_cleanup_vm_list_mutex_harness(mut_cleanup_locked_destroy), base_flags),
            ("src_device_cleanup_early_return_leak", build_device_cleanup_and_group_drain_harness(mut_dev_cleanup_leak, dev_grp_cleanup_fn), base_flags),
            ("src_os_user_name_lock_across_gc", build_os_user_name_leaf_mutex_harness(os_db_strdup_fn, mut_os_uname_gc), base_flags),
            ("src_vm_resize_rollback_stale_ps", build_vm_resize_rollback_harness(mut_vm_resize_stale), base_flags),
            ("src_vm_resize_target_not_restored", build_vm_resize_rollback_harness(mut_vm_resize_target), base_flags),
            ("src_cleanup_sync_destroy_without_lock", build_pstate_sync_and_intr_lifecycle_harness(cleanup_intr_fn, mut_cleanup_sync_nolock, cleanup_pstate_fn), base_flags),
            ("src_cleanup_intr_mut_leaked", build_pstate_sync_and_intr_lifecycle_harness(mut_cleanup_intr_nodestroy, cleanup_sync_fn, cleanup_pstate_fn), base_flags),
            ("src_setup_params_plain_store", build_setup_params_release_acquire_harness(get_so_fn, mut_set_so_plain, get_wl_fn, set_wl_fn), base_flags),
            ("src_error_number_to_string_r_oob", build_error_number_to_string_r_harness(mut_err_num_oob), ["--signed-overflow-check", "--pointer-check", "--bounds-check", "--pointer-overflow-check", "--unwinding-assertions", "--unwind", "24"]),
            ("src_signal_intr_calls_emulated_lock", build_signal_and_fork_reset_harness(mut_raise_sig_locked, fork_reset_hb_fn), base_flags),
            ("src_fork_reset_locks_heartbeat_mut", build_signal_and_fork_reset_harness(raise_sig_fn, mut_fork_reset_locked), base_flags),
            ("src_foreign_release_nolock", build_foreign_release_and_proc_signal_harness(mut_foreign_rel_nolock, borrow_foreign_fn, proc_signal_fn, proc_status_fn), base_flags),
            ("src_foreign_borrow_no_refcount_uaf", build_foreign_release_and_proc_signal_harness(release_foreign_fn, mut_borrow_no_ref, proc_signal_fn, proc_status_fn), base_flags),
            ("src_proc_signal_null_deref", build_foreign_release_and_proc_signal_harness(release_foreign_fn, borrow_foreign_fn, mut_proc_sig_nonull, proc_status_fn), base_flags),
            ("src_tcp_server_close_swapped_cas_ebadf", build_tcp_server_close_cas_harness(mut_tcp_close_swapped_cas), base_flags),
        ]

        for label, harness, flags in mutants:
            res = run_cbmc(cbmc_bin, harness, flags, tmp_dir, f"neg_{label}")
            if res.returncode == 0:
                print(f"FAIL: source-bound red-team mutant '{label}' escaped!", file=sys.stderr)
                return 1
            print(f"PASS [NEG-CAUGHT]: source-bound CBMC caught {label}")

    print("PASS [SOURCE-BOUND-CBMC]: 21/21 verbatim production C checks verified + 27/27 mutants caught.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify verbatim Gambit C functions with CBMC.")
    parser.add_argument("--gambit-src", type=Path, required=True, help="Path to Gambit source tree")
    parser.add_argument("--cbmc", default=os.environ.get("CBMC", "cbmc"), help="CBMC binary")
    args = parser.parse_args()

    if not shutil.which(args.cbmc):
        print(f"ERROR: CBMC binary '{args.cbmc}' not found in PATH", file=sys.stderr)
        return 1

    return verify_source_tree(args.gambit_src, args.cbmc)


if __name__ == "__main__":
    sys.exit(main())
