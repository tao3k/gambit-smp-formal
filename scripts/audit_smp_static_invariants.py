#!/usr/bin/env python3
"""Mechanical SMP static invariant auditor CLI and negative self-test runner."""
from __future__ import annotations

import argparse
import pathlib
import sys
import tempfile

from static_gates import (
    check_c_locks_no_gc_safepoint,
    check_cte_trace_and_module_config_invariants,
    check_device_port_seek_close_and_reentrant_err_invariants,
    check_fork_signal_will_and_exit_invariants,
    check_foreign_tls_fork_and_dyn_safety,
    check_mutex_unlock_before_destroy,
    check_scheduler_deq_and_start_on_invariants,
    check_scheme_structural_closure,
    check_signal_handler_async_safety,
    check_ticketlock_safepoint_and_gc_finalizer_invariants,
    check_universal_target_c_code,
    check_whole_codebase_ast_invariants,
    check_whole_surface_closure,
    run_all_gates,
)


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
            "{\n  ___SIGNAL_SAFE_WORD_STORE_RELEASE (&sigchld_pending, 1);\n}\n"
            "void f(void) {\n  device_group_lock(g);\n  g->list = 0;\n  device_group_unlock(g);\n}\n",
            encoding="utf-8",
        )
        (base / "lib" / "setup.c").write_text(
            "___EXP_FUNC(void,___raise_interrupt_from_signal_pstate) ___P((int a),(a) int a;)\n"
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
        (base / "lib" / "_io.scm").write_text(
            "(define-prim (##close-device port rdevice-condvar wdevice-condvar prim)\n"
            "  (##condvar-signal-no-reschedule! rdevice-condvar #t))\n"
            "(define-prim (##input-port-byte-position port)\n"
            "  (macro-port-mutex-lock! port) (macro-port-mutex-unlock! port))\n"
            "(define-prim (##output-port-byte-position port)\n"
            "  (macro-port-mutex-lock! port) (macro-port-mutex-unlock! port))\n",
            encoding="utf-8",
        )
        (base / "lib" / "os_base.c").write_text(
            "void err_ok(char *buf) { ERR_error_string_n(1, buf, 64); }\n",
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

        # Self-test 2b: non-signal-safe barrier/INTERRUPT_REQ in ___raise_interrupt_from_signal_pstate
        setup_p = base / "lib" / "setup.c"
        orig_setup = setup_p.read_text(encoding="utf-8")
        setup_p.write_text(
            "___EXP_FUNC(void,___raise_interrupt_from_signal_pstate) ___P((int a),(a) int a;)\n"
            "{\n  ___WORD_STORE_RELEASE(&x, 1);\n  ___SHARED_MEMORY_BARRIER();\n  if (___INTERRUPT_REQ(1)) ___STACK_TRIP_ON();\n}\n",
            encoding="utf-8",
        )
        e2b = check_signal_handler_async_safety(base)
        assert any("SIGNAL-SAFE" in e for e in e2b), f"Self-test 2b failed: {e2b}"
        setup_p.write_text(orig_setup, encoding="utf-8")
        print("PASS [SELF-TEST 2b]: Caught non-signal-safe barrier/INTERRUPT_REQ in ___raise_interrupt_from_signal_pstate")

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

        # Self-test 6a: unlocked ##input-port-byte-position and ##close-device without signal
        io_scm_p = base / "lib" / "_io.scm"
        orig_io_scm = io_scm_p.read_text(encoding="utf-8")
        io_scm_p.write_text(
            "(define-prim (##close-device port r w prim) (##os-device-close r 1))\n"
            "(define-prim (##input-port-byte-position port) (##os-device-stream-seek port 0 1))\n"
            "(define-prim (##output-port-byte-position port) (##os-device-stream-seek port 0 1))\n",
            encoding="utf-8",
        )
        e6a = check_device_port_seek_close_and_reentrant_err_invariants(base)
        assert len(e6a) >= 3, f"Self-test 6a failed: {e6a}"
        io_scm_p.write_text(orig_io_scm, encoding="utf-8")
        print("PASS [SELF-TEST 6a]: Caught unlocked byte-position seeks and unsignaled ##close-device")

        # Self-test 6b: static error buffers & ERR_error_string(..., NULL) in os_base.c
        os_base_p = base / "lib" / "os_base.c"
        orig_os_base = os_base_p.read_text(encoding="utf-8")
        os_base_p.write_text(
            "static char line_buf[128];\n"
            "static char buf[sizeof (txt) + 20];\n"
            "const char *m = ERR_error_string (e, NULL);\n",
            encoding="utf-8",
        )
        e6b = check_device_port_seek_close_and_reentrant_err_invariants(base)
        assert len(e6b) >= 3, f"Self-test 6b failed: {e6b}"
        os_base_p.write_text(orig_os_base, encoding="utf-8")
        print("PASS [SELF-TEST 6b]: Caught static error/syslog buffers and ERR_error_string(..., NULL)")

        # Self-test 6c: d->tls != NULL in ___device_tcp_client_select_raw_virt
        io_c_p = base / "lib" / "os_io.c"
        orig_io_c2 = io_c_p.read_text(encoding="utf-8")
        io_c_p.write_text(
            "void ___device_tcp_client_select_raw_virt(void) { if (d->tls != NULL) {} }\n",
            encoding="utf-8",
        )
        e6c = check_device_port_seek_close_and_reentrant_err_invariants(base)
        assert any("IO-TLS-SELECT" in e for e in e6c), f"Self-test 6c failed: {e6c}"
        io_c_p.write_text(orig_io_c2, encoding="utf-8")
        print("PASS [SELF-TEST 6c]: Caught concurrent d->tls != NULL read in tcp_client_select_raw_virt")

        # Self-test 7a: unlocked ##cte-mutate-top-cte! & in-place ##top-cte-add-macro-no-dups!
        eval_p = base / "lib" / "_eval.scm"
        eval_p.write_text(
            "(define (##cte-mutate-top-cte! cte proc) (##cte-top-cte-set! cte (proc (##cte-top-cte cte))))\n"
            "(define (##top-cte-add-macro-no-dups! top-cte name def) (##cte-parent-cte-set! top-cte def))\n",
            encoding="utf-8",
        )
        e7a = check_cte_trace_and_module_config_invariants(base)
        assert any("CTE-CAS" in e for e in e7a) and any("CTE-IMMUTABLE" in e for e in e7a), f"Self-test 7a failed: {e7a}"
        eval_p.unlink()
        print("PASS [SELF-TEST 7a]: Caught unlocked CTE RMW and in-place tail mutation")

        # Self-test 7b: unlocked ##trace/##untrace/##break/##unbreak in _repl.scm
        repl_p = base / "lib" / "_repl.scm"
        repl_p.write_text(
            "(define-prim (##trace proc) (set! ##trace-list (cons proc ##trace-list)))\n"
            "(define-prim (##untrace proc) (set! ##trace-list '()))\n"
            "(define-prim (##break proc) (set! ##break-list (cons proc ##break-list)))\n"
            "(define-prim (##unbreak proc) (set! ##break-list '()))\n",
            encoding="utf-8",
        )
        e7b = check_cte_trace_and_module_config_invariants(base)
        assert len([e for e in e7b if "REPL-TRACE-LOCK" in e]) == 4, f"Self-test 7b failed: {e7b}"
        repl_p.unlink()
        print("PASS [SELF-TEST 7b]: Caught unlocked ##trace/##untrace/##break/##unbreak")

        # Self-test 7c: unlocked module-whitelist/search-order RMW & unfenced setup.c getters/setters
        mod_p = base / "lib" / "_module.scm"
        mod_p.write_text(
            "(define-prim&proc (module-whitelist-reset!) (##set-module-whitelist! '()))\n"
            "(define-prim&proc (module-whitelist-add! s) (##set-module-whitelist! (cons s (##get-module-whitelist))))\n"
            "(define-prim&proc (module-search-order-reset!) (##set-module-search-order! '()))\n"
            "(define-primitive (module-search-order-add! d) (##set-module-search-order! (cons d (##get-module-search-order))))\n",
            encoding="utf-8",
        )
        setup_p = base / "lib" / "setup.c"
        orig_setup = setup_p.read_text(encoding="utf-8")
        setup_p.write_text(
            "___EXP_FUNC(___UCS_2STRING*,___get_module_search_order) ___PVOID { return x; }\n"
            "___EXP_FUNC(void,___set_module_search_order)(___UCS_2STRING *x) { y = x; }\n"
            "___EXP_FUNC(___UCS_2STRING*,___get_module_whitelist) ___PVOID { return x; }\n"
            "___EXP_FUNC(void,___set_module_whitelist)(___UCS_2STRING *x) { y = x; }\n",
            encoding="utf-8",
        )
        e7c = check_cte_trace_and_module_config_invariants(base)
        assert len([e for e in e7c if "MODULE-CFG-LOCK" in e]) == 4 and len([e for e in e7c if "SETUP-PUB" in e]) == 4, f"Self-test 7c failed: {e7c}"
        mod_p.unlink()
        setup_p.write_text(orig_setup, encoding="utf-8")
        print("PASS [SELF-TEST 7c]: Caught unlocked module-config RMW and unfenced setup_params pointers")

        # Self-test 8a: fork child calling ___cleanup_all_interrupt_handling
        io_p8 = base / "lib" / "os_io.c"
        orig_io8 = io_p8.read_text(encoding="utf-8")
        io_p8.write_text("void f(void) { if (pid == 0) { ___cleanup_all_interrupt_handling (); } }\n", encoding="utf-8")
        e8a = check_fork_signal_will_and_exit_invariants(base)
        assert any("FORK-LOCK" in e for e in e8a), f"Self-test 8a failed: {e8a}"
        io_p8.write_text(orig_io8, encoding="utf-8")
        print("PASS [SELF-TEST 8a]: Caught fork child calling ___cleanup_all_interrupt_handling")

        # Self-test 8b: signal handler calling ordinary ___raise_interrupt & missing fence in ordinary producer
        os_setup_p8 = base / "lib" / "os_setup.c"
        os_setup_p8.write_text(
            "___HIDDEN void heartbeat_intr(void) { ___raise_interrupt(1); }\n"
            "___HIDDEN void user_intr(void) { ___raise_interrupt_pstate(p, 1); }\n"
            "___HIDDEN void terminate_intr(void) { ___raise_interrupt(1); }\n",
            encoding="utf-8",
        )
        setup_p.write_text(
            "___EXP_FUNC(void,___raise_interrupt_pstate)(void) { ___SIGNAL_SAFE_MEMORY_BARRIER(); }\n",
            encoding="utf-8",
        )
        e8b = check_fork_signal_will_and_exit_invariants(base)
        assert len([e for e in e8b if "SIG-INTR-SEP" in e]) == 3 and any("PROD-INTR-FENCE" in e for e in e8b), f"Self-test 8b failed: {e8b}"
        os_setup_p8.unlink()
        setup_p.write_text(orig_setup, encoding="utf-8")
        print("PASS [SELF-TEST 8b]: Caught unseparated signal handlers and unfenced ordinary interrupt producer")

        # Self-test 8c: plain will reads and 2-state ##exit-cleanup
        kern_p8 = base / "lib" / "_kernel.scm"
        kern_p8.write_text(
            "(define-prim (##will-execute! will) (let ((a (##will-action will))) (##will-testator-set! will #f)))\n"
            "(define-prim (##gc-final-will-registry!) (##will-action w))\n"
            "(define-prim (##exit-cleanup) (##vector-cas! ##cleaning-up-box 0 #t #f))\n",
            encoding="utf-8",
        )
        e8c = check_fork_signal_will_and_exit_invariants(base)
        assert len([e for e in e8c if "WILL-ATOMIC" in e]) == 2 and any("EXIT-3STATE" in e for e in e8c), f"Self-test 8c failed: {e8c}"
        kern_p8.unlink()
        print("PASS [SELF-TEST 8c]: Caught plain will reads and 2-state ##exit-cleanup")

        # Self-test 9a: non-atomic ___release_foreign, non-atomic openssl_initialized,
        # unlocked ___os_device_process_fork, unguarded dlerror(), and static alt_seq
        c_intf_p9 = base / "lib" / "c_intf.c"
        c_intf_p9.write_text(
            "___EXP_FUNC(___SCMOBJ,___release_foreign)(___SCMOBJ obj) {\n"
            "  ptr = ___FOREIGN_PTR_FIELD(obj);\n"
            "  ___FOREIGN_RELEASE_FN_FIELD(obj) = 0;\n"
            "}\n",
            encoding="utf-8",
        )
        kern_p9 = base / "lib" / "_kernel.scm"
        kern_p9.write_text(
            "(define-prim (##foreign-released? f) ___FOREIGN_PTR_FIELD(___ARG1))\n",
            encoding="utf-8",
        )
        io_p9 = base / "lib" / "os_io.c"
        orig_io9 = io_p9.read_text(encoding="utf-8")
        io_p9.write_text(
            "___HIDDEN int openssl_initialized = 0;\n"
            "___SCMOBJ ___os_make_tls_context(void) { if (openssl_initialized == 0) openssl_initialized = 1; }\n"
            "___SCMOBJ ___os_device_process_fork(void) {\n"
            "  ___thread_sigmask (SIG_SETMASK, &all, &previous);\n"
            "  ___NONNULLPOINTER_to_SCMOBJ(x);\n"
            "  d->pid = pid;\n"
            "}\n"
            "___SCMOBJ ___os_device_process_signal(void) { device_process_status_lock (d); }\n"
            "___SCMOBJ ___os_device_process_pid(void) { return d->pid; }\n",
            encoding="utf-8",
        )
        dyn_p9 = base / "lib" / "os_dyn.c"
        dyn_p9.write_text(
            "void f(void) { ___NONNULLCHARSTRING_to_SCMOBJ(ps, dlerror (), &r, 0); }\n",
            encoding="utf-8",
        )
        tty_h9 = base / "lib" / "os_tty.h"
        tty_h9.write_text("char *key_seq;\n", encoding="utf-8")
        tty_c9 = base / "lib" / "os_tty.c"
        orig_tty9 = tty_c9.read_text(encoding="utf-8")
        tty_c9.write_text("static char alt_seq[3];\n", encoding="utf-8")
        e9 = check_foreign_tls_fork_and_dyn_safety(base)
        assert any("FOREIGN-RELEASE" in e for e in e9) and any("OPENSSL-ONCE" in e for e in e9) \
            and any("PROC-FORK" in e for e in e9) and any("PROC-NULL-GUARD" in e for e in e9) \
            and any("DLERROR-NULL" in e for e in e9) and any("TTY-ALT-SEQ" in e for e in e9), \
            f"Self-test 9a failed: {e9}"
        c_intf_p9.unlink()
        kern_p9.unlink()
        dyn_p9.unlink()
        tty_h9.unlink()
        io_p9.write_text(orig_io9, encoding="utf-8")
        tty_c9.write_text(orig_tty9, encoding="utf-8")
        print("PASS [SELF-TEST 9a]: Caught non-atomic foreign release, OpenSSL init race, fork PID/NULL bugs, dlerror NULL, and static alt_seq")

        # Self-test 10a: Zero-whitelist structural C gate catches function-local static buffer,
        # unlocked non-reentrant libc, unreset fork, and non-atomic foreign/refcount mutation
        ws_p = base / "lib" / "os_time.c"
        orig_ws = ws_p.read_text(encoding="utf-8")
        ws_p.write_text(
            "void bad_surface(void *h, int x) {\n"
            "  static char racy_local_buf[64];\n"
            "  char *p = strtok(racy_local_buf, \",\");\n"
            "  pid_t pid = fork ();\n"
            "  ___FOREIGN_PTR(x) = 0;\n"
            "  h->refcount++;\n"
            "}\n",
            encoding="utf-8",
        )
        e10 = check_whole_surface_closure(base)
        assert any("WHOLE-SURFACE-STATIC-BUF" in e for e in e10) \
            and any("WHOLE-SURFACE-LIBC" in e for e in e10) \
            and any("WHOLE-SURFACE-FORK" in e for e in e10) \
            and sum(1 for e in e10 if "WHOLE-SURFACE-ATOMIC" in e) == 2, \
            f"Self-test 10a failed: {e10}"
        ws_p.write_text(orig_ws, encoding="utf-8")
        print("PASS [SELF-TEST 10a]: Zero-whitelist C gate caught local static buf, unlocked libc, unreset fork, and non-atomic foreign/refcount")

        # Self-test 11a: Zero-whitelist structural Scheme gate catches dynamic CAS-box
        # ##vector-set! bypass and unlocked self-referential global RMW
        scm_p = base / "lib" / "_kernel.scm"
        scm_p.write_text(
            "(define (cas-user) (##vector-cas! ##dyn-discovered-box 0 #t #f))\n"
            "(define (bad-bypass) (##vector-set! ##dyn-discovered-box 0 #f))\n"
            "(define (bad-rmw x)\n"
            "  ;; padding lines separating from cas-user window\n"
            + ("\n" * 30)
            + "  (set! ##shared-list (##cons x ##shared-list)))\n",
            encoding="utf-8",
        )
        e11 = check_scheme_structural_closure(base)
        assert any("SCHEME-CAS-BOX-INTEGRITY" in e for e in e11) \
            and any("SCHEME-GLOBAL-RMW-SYNC" in e for e in e11), \
            f"Self-test 11a failed: {e11}"
        scm_p.unlink()
        print("PASS [SELF-TEST 11a]: Zero-whitelist Scheme gate caught dynamic CAS-box bypass and unlocked global RMW")

        # Self-test 12a: CTE plain ##vector-ref reader, bare macro-mutex-lock! in _module/_repl,
        # ##thread-yield! spin in ##exit-cleanup / ##exit-with-err-code-no-cleanup,
        # raw t2 reinstall (ABA) in absorb-child!, raw ___FOREIGN_PTR_FIELD in os_io.c,
        # and missing post-registration reap in ordinary open-process.
        eval_p12 = base / "lib" / "_eval.scm"
        eval_p12.write_text("(define (##cte-top-cte cte) (##vector-ref cte 0))\n", encoding="utf-8")
        mod_p12 = base / "lib" / "_module.scm"
        mod_p12.write_text(
            "(define-primitive (module-search-order-add! dir)\n"
            "  (macro-mutex-lock! ##module-config-mutex #f (macro-current-thread))\n"
            "  (##set-module-search-order! dir)\n"
            "  (macro-mutex-unlock! ##module-config-mutex))\n",
            encoding="utf-8",
        )
        repl_p12 = base / "lib" / "_repl.scm"
        repl_p12.write_text(
            "(define-prim (##trace proc)\n"
            "  (macro-mutex-lock! ##trace-break-mutex #f (macro-current-thread))\n"
            "  (macro-mutex-unlock! ##trace-break-mutex))\n",
            encoding="utf-8",
        )
        e12_io = check_cte_trace_and_module_config_invariants(base)
        assert any("CTE-ACQUIRE-READ" in e for e in e12_io) \
            and any("MODULE-CFG-LOCK" in e for e in e12_io) \
            and any("REPL-TRACE-LOCK" in e for e in e12_io), \
            f"Self-test 12a (CTE/module/repl) failed: {e12_io}"
        eval_p12.unlink()
        mod_p12.unlink()
        repl_p12.unlink()

        kern_p12 = base / "lib" / "_kernel.scm"
        kern_p12.write_text(
            "(define-prim (##exit-cleanup) (let wait () (##thread-yield!) 'done))\n"
            "(define-prim (##exit-with-err-code-no-cleanup err) (let park () (##thread-yield!) (park)))\n"
            "(define (absorb-child! r1 tok res) (##vector-cas! r1 1 t2 #t))\n",
            encoding="utf-8",
        )
        e12_k = check_fork_signal_will_and_exit_invariants(base)
        assert sum(1 for e in e12_k if "EXIT-NO-SPIN-YIELD" in e) >= 2 \
            and any("PROMISE-ABA-TOKEN" in e for e in e12_k), \
            f"Self-test 12a (exit/ABA) failed: {e12_k}"
        kern_p12.unlink()

        io_p12 = base / "lib" / "os_io.c"
        orig_io12 = io_p12.read_text(encoding="utf-8")
        io_p12.write_text(
            "___SCMOBJ ___os_device_process_status(___SCMOBJ dev) {\n"
            "  ___device_process *d = ___CAST(___device_process*, ___FOREIGN_PTR_FIELD(dev));\n"
            "  return d->status;\n"
            "}\n"
            "void open_proc(void) {\n"
            "  e = ___device_process_setup_from_pid(&d, dgroup, pid, 0, 1, 3);\n"
            "  device_transfer_close_responsibility((___device*)d);\n"
            "}\n",
            encoding="utf-8",
        )
        e12_c = check_foreign_tls_fork_and_dyn_safety(base)
        assert any("FOREIGN-DEVICE-BORROW" in e for e in e12_c) \
            and any("PROC-SETUP-REAP" in e for e in e12_c) \
            and any("PROC-NULL-GUARD" in e for e in e12_c), \
            f"Self-test 12a (foreign-borrow/open-process) failed: {e12_c}"
        io_p12.write_text(orig_io12, encoding="utf-8")
        print("PASS [SELF-TEST 12a]: Caught CTE plain read, bare mutex-lock!, exit spin-yield, promise ABA, raw FOREIGN_PTR, and open-process missing reap")

        # 13a. Whole-codebase AST laws (zero-regex): raw foreign ptr in os_tty.c, bare mutex,
        #      boolean CAS spinlock, plain read of CAS global, missing reap in setup_from_pid
        tty_p13 = base / "lib" / "os_tty.c"
        orig_tty13 = tty_p13.read_text(encoding="utf-8")
        tty_p13.write_text(
            "___SCMOBJ ___os_device_tty_bad(___SCMOBJ dev) {\n"
            "  ___device_tty *d = ___CAST(___device_tty*, ___FOREIGN_PTR_FIELD(dev));\n"
            "  return ___VOID;\n}\n",
            encoding="utf-8",
        )
        scm_p13 = base / "lib" / "_ast_test.scm"
        scm_p13.write_text(
            "(define ##ast-box (##vector #f))\n"
            "(define-prim (##ast-bare-lock m)\n"
            "  (macro-mutex-lock! m #f (macro-current-thread))\n"
            "  (macro-mutex-unlock! m))\n"
            "(define-prim (##ast-spin-lock lock)\n"
            "  (let spin ()\n"
            "    (if (##not (##eq? (##vector-cas! ##ast-box 0 #t #f) #f))\n"
            "        (spin))))\n"
            "(define-prim (##ast-plain-read) (##vector-ref ##ast-box 0))\n",
            encoding="utf-8",
        )
        e13 = check_whole_codebase_ast_invariants(base)
        assert any("AST-LAW1" in e for e in e13) \
            and any("AST-LAW2" in e for e in e13) \
            and any("AST-LAW3" in e for e in e13) \
            and any("AST-LAW4" in e for e in e13), \
            f"Self-test 13a (whole-codebase AST laws) failed: {e13}"
        tty_p13.write_text(orig_tty13, encoding="utf-8")
        scm_p13.unlink()
        print("PASS [SELF-TEST 13a]: Whole-codebase AST laws caught os_tty raw FOREIGN_PTR, bare mutex, CAS spinlock, and unpaired plain read")

        # 13b. AST-LAW6: swapped STAGE_CLOSED/STAGE_OPEN CAS and unlocked effective-priority-set!
        io_p13b = base / "lib" / "os_io.c"
        orig_io13b = io_p13b.read_text(encoding="utf-8")
        io_p13b.write_text(
            "int bad_close(void) { return ___COMPARE_AND_SWAP_WORD(&d->read_stage, ___STAGE_CLOSED, ___STAGE_OPEN); }\n",
            encoding="utf-8",
        )
        th_p13b = base / "lib" / "_thread.scm"
        orig_th13b = th_p13b.read_text(encoding="utf-8")
        th_p13b.write_text(
            "(define-prim (##thread-effective-priority-downgrade! thread)\n"
            "  (macro-effective-priority-set! (macro-thread-floats thread) 0.0))\n",
            encoding="utf-8",
        )
        e13b = check_whole_codebase_ast_invariants(base)
        assert any("AST-LAW6[swapped-stage-cas]" in e for e in e13b) \
            and any("AST-LAW6[unlocked-effective-priority]" in e for e in e13b), \
            f"Self-test 13b (AST-LAW6) failed: {e13b}"
        io_p13b.write_text(orig_io13b, encoding="utf-8")
        th_p13b.write_text(orig_th13b, encoding="utf-8")
        print("PASS [SELF-TEST 13b]: AST-LAW6 caught swapped STAGE_CLOSED/STAGE_OPEN CAS and unlocked macro-effective-priority-set!")

        # 13c. AST-LAW7: C atomic-pairing X-ray (plain read_stage in os_tty.c, plain sigchld_pending, plain stack_start write)
        tty_p13c = base / "lib" / "os_tty.c"
        orig_tty13c = tty_p13c.read_text(encoding="utf-8")
        tty_p13c.write_text(
            "int bad_tty(void *self) {\n"
            "  if (d->base.base.read_stage != ___STAGE_OPEN) return -1;\n"
            "  ___ps->stack_start = alloc_stack_start;\n"
            "  return 0;\n}\n",
            encoding="utf-8",
        )
        e13c = check_whole_codebase_ast_invariants(base)
        assert any("AST-LAW7[unpaired-c-atomic]" in e for e in e13c) \
            and any("AST-LAW7[unpaired-c-atomic-write]" in e for e in e13c), \
            f"Self-test 13c (AST-LAW7) failed: {e13c}"
        tty_p13c.write_text(orig_tty13c, encoding="utf-8")
        print("PASS [SELF-TEST 13c]: AST-LAW7 caught plain read_stage access in os_tty.c and plain stack_start write")

        # 13d. AST-LAW7: plain ___GCHASHTABLE_FLAGS read in gc_hash_table_rehash_in_situ
        mem_p13d = base / "lib" / "mem.c"
        orig_mem13d = mem_p13d.read_text(encoding="utf-8")
        mem_p13d.write_text(
            "___HIDDEN void gc_hash_table_rehash_in_situ(___SCMOBJ ht) {\n"
            "  if (body[___GCHASHTABLE_FLAGS]) return;\n"
            "}\n",
            encoding="utf-8",
        )
        e13d = check_whole_codebase_ast_invariants(base)
        assert any("AST-LAW7[unpaired-gcht-flags]" in e for e in e13d), f"Self-test 13d failed: {e13d}"
        mem_p13d.write_text(orig_mem13d, encoding="utf-8")
        print("PASS [SELF-TEST 13d]: AST-LAW7 caught plain ___GCHASHTABLE_FLAGS read in gc_hash_table_rehash_in_situ")

        # 13e. AST-LAW8: unbarriered ___COMPARE_AND_SWAP_WORD on ___SYMKEY_NAME_FIELD in lib/gambit/symkey/symkey.scm
        sym_dir = base / "lib" / "gambit" / "symkey"
        sym_dir.mkdir(parents=True, exist_ok=True)
        sym_p13e = sym_dir / "symkey.scm"
        sym_p13e.write_text(
            '(define (s sym exp fresh)\n'
            '  (macro-case-target\n'
            '   ((c C) (##c-code "___SCMOBJ prev = ___COMPARE_AND_SWAP_WORD(&___SYMKEY_NAME_FIELD(___ARG1), ___ARG2, ___ARG3);" sym exp fresh))\n'
            '   (else fresh)))\n',
            encoding="utf-8",
        )
        e13e = check_whole_codebase_ast_invariants(base)
        assert any("AST-LAW8[unbarriered-slot-cas]" in e for e in e13e), f"Self-test 13e failed: {e13e}"
        sym_p13e.unlink()
        print("PASS [SELF-TEST 13e]: AST-LAW8 caught unbarriered ___COMPARE_AND_SWAP_WORD on ___SYMKEY_NAME_FIELD")

        # 13f. AST-LAW8: raw memmove on pointer-bearing ___VECTORELEM / ___FIELD(BOXVALUES, ...)
        #      (rejected even when ___GC_WRITE_BARRIER_RANGE is present; requires ___GC_MOVE_SLOTS)
        std_hdr = base / "lib" / "_std#.scm"
        std_hdr.write_text(
            '(define (mv a b c d e)\n'
            '  (macro-case-target\n'
            '   ((c C) (##c-code "___WORD *dst = &___FIELD(BOXVALUES,___ARG4,0); ___GC_WRITE_BARRIER_RANGE(___ps, ___ARG4, dst, 1); memmove(dst, src, len);" a b c d e))\n'
            '   (else d)))\n',
            encoding="utf-8",
        )
        e13f = check_whole_codebase_ast_invariants(base)
        assert any("AST-LAW8[nonatomic-slot-memmove]" in e for e in e13f), f"Self-test 13f failed: {e13f}"
        std_hdr.unlink()
        print("PASS [SELF-TEST 13f]: AST-LAW8 caught non-atomic memmove on pointer-bearing BOXVALUES slot")

        # 13g. AST-LAW9: bootstrap .scm vs .c barrier drift (_std#.scm vs _std.c)
        std_scm = base / "lib" / "_std.scm"
        std_c = base / "lib" / "_std.c"
        std_scm.write_text('(define (ok x) x)\n', encoding="utf-8")
        std_hdr.write_text(
            '(define (mv a)\n'
            '  (macro-case-target\n'
            '   ((c C) (##c-code "___WORD *dst = &___VECTORELEM(___ARG1,0); ___GC_MOVE_SLOTS(___ps, ___ARG1, dst, dst, 1);" a))\n'
            '   (else a)))\n',
            encoding="utf-8",
        )
        std_c.write_text("/* stale _std.c missing ___GC_MOVE_SLOTS */\n", encoding="utf-8")
        e13g = check_whole_codebase_ast_invariants(base)
        assert any("AST-LAW9[bootstrap-barrier-parity]" in e for e in e13g), f"Self-test 13g failed: {e13g}"
        std_scm.unlink()
        std_hdr.unlink()
        std_c.unlink()
        print("PASS [SELF-TEST 13g]: AST-LAW9 caught bootstrap .scm vs .c GC barrier parity drift")

        # 13h. AST-LAW7: plain non-atomic msection ->gc_role read/write in mem.c
        mem_p13h = base / "lib" / "mem.c"
        orig_mem13h = mem_p13h.read_text(encoding="utf-8")
        mem_p13h.write_text(
            "int bad_surv_budget(___msection *cs) {\n"
            "  return (cs->gc_role == 7) ? 1 : 0;\n"
            "}\n",
            encoding="utf-8",
        )
        e13h = check_whole_codebase_ast_invariants(base)
        assert any("AST-LAW7[unpaired-c-atomic]" in e and "gc_role" in e for e in e13h), f"Self-test 13h failed: {e13h}"
        mem_p13h.write_text(orig_mem13h, encoding="utf-8")
        print("PASS [SELF-TEST 13h]: AST-LAW7 caught plain non-atomic msection ->gc_role access")

        # 13i. AST-LAW10: unbarriered post-allocation C structure field stores in lib/os_setup.c
        os_setup_p13i = base / "lib" / "os_setup.c"
        orig_os_setup13i = os_setup_p13i.read_text(encoding="utf-8") if os_setup_p13i.is_file() else None
        os_setup_p13i.write_text(
            "void bad_host_info(___processor_state ___ps, ___SCMOBJ x) {\n"
            "  ___FIELD(STRUCTURE, ___ps->saved[0], 1) = x;\n"
            "}\n",
            encoding="utf-8",
        )
        e13i = check_whole_codebase_ast_invariants(base)
        assert any("AST-LAW10[unbarriered-c-struct-store]" in e for e in e13i), f"Self-test 13i failed: {e13i}"
        if orig_os_setup13i is None:
            os_setup_p13i.unlink()
        else:
            os_setup_p13i.write_text(orig_os_setup13i, encoding="utf-8")
        print("PASS [SELF-TEST 13i]: AST-LAW10 caught unbarriered post-allocation C structure field store in os_setup.c")

        # 13j. AST-LAW10: legacy ___gc_hash_table_set_ps(0, ...) null-ps barrier bypass & unguarded wb_hot_still_obj_
        mem_p13j = base / "lib" / "mem.c"
        orig_mem13j = mem_p13j.read_text(encoding="utf-8")
        mem_hdr_dir = base / "include" / "_gambit"
        mem_hdr_dir.mkdir(parents=True, exist_ok=True)
        mem_hdr_13j = mem_hdr_dir / "memory_state.h.in"
        orig_hdr_13j = mem_hdr_13j.read_text(encoding="utf-8") if mem_hdr_13j.is_file() else None
        mem_hdr_13j.write_text("#define ___STILL_DIRTY_CARDS 8\n", encoding="utf-8")
        mem_p13j.write_text(
            "___SCMOBJ ___gc_hash_table_set(___SCMOBJ ht, ___SCMOBJ k, ___SCMOBJ v) {\n"
            "  return ___gc_hash_table_set_ps(0, ht, k, v);\n"
            "}\n"
            "void bad_hot_cache(___processor_state ps, ___SCMOBJ obj) {\n"
            "  ps->mem.wb_hot_still_obj_ = obj;\n"
            "}\n",
            encoding="utf-8",
        )
        e13j = check_whole_codebase_ast_invariants(base)
        assert any("AST-LAW10[null-ps-hash-table-barrier]" in e for e in e13j) \
            and any("AST-LAW10[still-dirty-cards-hot-cache]" in e for e in e13j), \
            f"Self-test 13j failed: {e13j}"
        mem_p13j.write_text(orig_mem13j, encoding="utf-8")
        if orig_hdr_13j is None:
            mem_hdr_13j.unlink()
        else:
            mem_hdr_13j.write_text(orig_hdr_13j, encoding="utf-8")
        print("PASS [SELF-TEST 13j]: AST-LAW10 caught null-ps hash-table barrier bypass and unguarded wb_hot_still_obj_ caching")

        # 14. Gate 13: ticketlock-safepoint disjointness + safe-mode macro + GC finalizer reentrancy
        th_c_14 = base / "lib" / "_thread.c"
        th_c_14.write_text(
            "#define ___PH_PROC ___H_bad_lock_alloc\n"
            "___PRIMITIVELOCK(___R1,___FIX(1L),___FIX(9L))\n"
            "___CHECK_HEAP(1,4096)\n"
            "___PRIMITIVEUNLOCK(___R1,___FIX(1L),___FIX(9L))\n",
            encoding="utf-8",
        )
        th_dir_14 = base / "lib" / "_thread"
        th_dir_14.mkdir(parents=True, exist_ok=True)
        (th_dir_14 / "hdr-smp-thread-ops.scm").write_text(
            "(##define-macro (macro-mutex-lock! mutex t o)\n"
            "  `(let () (##declare (not interrupts-enabled)) #t))\n",
            encoding="utf-8",
        )
        (th_dir_14 / "smp-thread-execution.scm").write_text(
            "(define-prim (##gc-interrupt!)\n"
            "  (##interrupt-some-thread-async! ##handle-gc-interrupt!))\n"
            "(define-prim (thread-send thread obj)\n"
            "  (macro-lock-thread! thread))\n",
            encoding="utf-8",
        )
        e14 = check_ticketlock_safepoint_and_gc_finalizer_invariants(base)
        assert any("TICKETLOCK-SAFEPOINT" in e for e in e14) \
            and any("TICKETLOCK-MACRO-SAFE" in e for e in e14) \
            and any("GC-FINALIZER-REENTRANCY" in e for e in e14) \
            and any("TICKETLOCK-NO-INTR" in e for e in e14), f"Self-test 14 failed: {e14}"
        th_c_14.unlink()
        (th_dir_14 / "hdr-smp-thread-ops.scm").unlink()
        (th_dir_14 / "smp-thread-execution.scm").unlink()
        print("PASS [SELF-TEST 14]: Gate 13 caught CHECK_HEAP under PRIMITIVELOCK, unsafe macro-mutex-lock!, GC finalizer bypass, and missing not-interrupts-enabled")


def main() -> int:
    ap = argparse.ArgumentParser(description="Mechanical SMP static invariant auditor")
    ap.add_argument("--gambit-src", type=pathlib.Path, help="Path to Gambit source tree")
    ap.add_argument("--self-test", action="store_true", help="Run negative self-tests for all 11 static gates")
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
        print("[STATIC-AUDIT-PASS] All 12 mechanical SMP static invariant gates (incl. 5 whole-codebase AST laws) passed (0 violations).")
    elif not args.self_test:
        ap.error("Provide --gambit-src and/or --self-test")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
