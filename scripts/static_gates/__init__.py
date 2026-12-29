"""Mechanical SMP static invariant gates package."""
from __future__ import annotations

import pathlib

from .c_gates import (
    check_c_locks_no_gc_safepoint,
    check_mutex_unlock_before_destroy,
    check_signal_handler_async_safety,
    check_ticketlock_safepoint_and_gc_finalizer_invariants,
)
from .fork_reap_will_exit_gates import check_fork_signal_will_and_exit_invariants
from .foreign_tls_fork_gates import check_foreign_tls_fork_and_dyn_safety
from .scheme_structural_gates import check_scheme_structural_closure
from .whole_codebase_ast_gates import check_whole_codebase_ast_invariants
from .whole_surface_closure_gates import check_whole_surface_closure
from .scheme_io_gates import (
    check_cte_trace_and_module_config_invariants,
    check_device_port_seek_close_and_reentrant_err_invariants,
    check_scheduler_deq_and_start_on_invariants,
    check_universal_target_c_code,
)


def run_all_gates(root: pathlib.Path) -> list[str]:
    errors: list[str] = []
    errors.extend(check_universal_target_c_code(root))
    errors.extend(check_signal_handler_async_safety(root))
    errors.extend(check_c_locks_no_gc_safepoint(root))
    errors.extend(check_ticketlock_safepoint_and_gc_finalizer_invariants(root))
    errors.extend(check_mutex_unlock_before_destroy(root))
    errors.extend(check_scheduler_deq_and_start_on_invariants(root))
    errors.extend(check_device_port_seek_close_and_reentrant_err_invariants(root))
    errors.extend(check_cte_trace_and_module_config_invariants(root))
    errors.extend(check_fork_signal_will_and_exit_invariants(root))
    errors.extend(check_foreign_tls_fork_and_dyn_safety(root))
    errors.extend(check_whole_surface_closure(root))
    errors.extend(check_scheme_structural_closure(root))
    errors.extend(check_whole_codebase_ast_invariants(root))
    return errors
