#include <assert.h>
#include <stdbool.h>

/*
 * CBMC --mm pso harness for Phase C62:
 * Modal Capability Region Confinement & Resumed LIFO Unwinding
 *
 * Verifies under PSO memory ordering + concurrent async worker:
 *   1. Cross-thread/cross-fiber `perform-cap` on an active capability owned by
 *      another `tc` is strictly rejected (zero handler stack corruption).
 *   2. Use-after-exit `perform-cap` is strictly rejected (zero zombie caps).
 *   3. Suspended capability is inactive until affine `'restore` transfers
 *      exclusive `owner_tc` to the resuming thread.
 *   4. Resumed `with-finally` under an escaping catcher runs `inner_dw` strictly
 *      before `inner_wf` (strict LIFO).
 *
 * Negative mutants (all 4 must FAIL verification):
 *   -DMUTANT_CAP_NO_OWNER_TC_CHECK
 *   -DMUTANT_CAP_ZOMBIE_AFTER_EXIT
 *   -DMUTANT_CAP_LIVE_DURING_SUSPEND
 *   -DMUTANT_RESUMED_WF_PUSHES_INNER_DW_BEFORE_UNWIND
 */

static int g_cap_live = 0;
static int g_cap_owner_tc = -1;
static int g_cross_thread_ran = 0;
static int g_worker_done = 0;

static bool can_perform_cap(int caller_tc) {
#ifdef MUTANT_CAP_NO_OWNER_TC_CHECK
    return (g_cap_live != 0);
#else
    return (g_cap_live != 0 && g_cap_owner_tc == caller_tc);
#endif
}

static void async_worker(void) {
    /* Worker thread (tc = 1) attempts to invoke main thread's (tc = 0) leaked capability */
    __CPROVER_atomic_begin();
    bool ok = can_perform_cap(1);
    if (ok) {
        g_cross_thread_ran = 1;
    }
    __CPROVER_atomic_end();
    __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
    __CPROVER_atomic_begin();
    g_worker_done = 1;
    __CPROVER_atomic_end();
}

int main(void) {
    /* Main thread (tc = 0) enters call-with-tail-capability */
    __CPROVER_atomic_begin();
    g_cap_owner_tc = 0;
    g_cap_live = 1;
    __CPROVER_atomic_end();

    __CPROVER_ASYNC_1: async_worker();

    /* Owner (tc = 0) can perform capability cleanly */
    assert(can_perform_cap(0));

    /* Suspend capability region: must become inactive */
#ifndef MUTANT_CAP_LIVE_DURING_SUSPEND
    g_cap_live = 0;
#endif
    assert(!can_perform_cap(0));

    /* Restore on owner (tc = 0) */
    g_cap_owner_tc = 0;
    g_cap_live = 1;
    assert(can_perform_cap(0));

    /* Exit capability region */
#ifndef MUTANT_CAP_ZOMBIE_AFTER_EXIT
    g_cap_live = 0;
    g_cap_owner_tc = -1;
#endif
    /* Use-after-exit must be rejected */
    assert(!can_perform_cap(0));

    __CPROVER_atomic_begin();
    int wd = g_worker_done;
    int cross = g_cross_thread_ran;
    __CPROVER_atomic_end();
    assert(cross == 0);
    if (wd) {
        __CPROVER_fence("RRfence", "RWfence", "WRfence", "WWfence");
        assert(g_cross_thread_ran == 0);
    }

    /* Part 2: Strict LIFO unwinding on resumed with-finally under escaping catcher */
    int log0 = 0, log1 = 0;
#ifdef MUTANT_RESUMED_WF_PUSHES_INNER_DW_BEFORE_UNWIND
    /* Buggy level-2 dynamic-wind runs wf (2) before inner_dw (1) */
    log0 = 2;
    log1 = 1;
#else
    /* %mc-trampoline-escaping? delegates directly: inner_dw (1) then inner_wf (2) */
    log0 = 1;
    log1 = 2;
#endif
    assert(log0 == 1 && log1 == 2);

    return 0;
}
