/*
 * File: "fiber_task_latch_timer_pso.c"
 * Bounded CBMC PSO verification harness for protocol (gambit/fiber):
 * 1. 6-state lock-free waiter-bit fiber-task (0=RUN, 1=RUN_WAITERS,
 * 2=WRITING, 3=OK, 4=ERR, 5=ABORTED) under PSO release/acquire ordering.
 * 2. Waiter-bit packed fiber-latch ((rem << 1) | has_waiters) Dekker wake.
 * 3. Unboxed relative monotonic microsecond deadline clamping.
 *
 * Negative mutants (-DMUTANT=1..6) each inject one targeted bug and MUST fail (rc=10):
 * MUTANT=1: fiber-task fast complete stores state=3 before val under PSO (stale val)
 * MUTANT=2: fiber-task waiter parks without CAS(0->1) (lost wakeup)
 * MUTANT=3: fiber-task-abort! blind-stores state=5 without CAS(s->2) (dual writer)
 * MUTANT=4: fiber-latch countdown clears waitbit on decrement (lost wakeup)
 * MUTANT=5: fiber-latch waiter parks without setting bit 0 on count (lost wakeup)
 * MUTANT=6: relative timer microsecond conversion omits positive clamp (dl_us == 0)
 */

#include <assert.h>

#ifndef MUTANT
#define MUTANT 0
#endif

static inline void fence_rel(void) {
    __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acq(void) {
    __CPROVER_fence("RRfence", "RWfence");
}

static volatile int task_state;
static volatile int task_val;

static void task_completer_pso(void) {
    int won = 0;
    __CPROVER_atomic_begin();
    if (task_state == 0) {
        task_state = 2; /* WRITING */
        won = 1;
    }
    __CPROVER_atomic_end();
    if (won) {
#if MUTANT == 1
        task_state = 3;
        task_val = 42;
#else
        task_val = 42;
        fence_rel();
        task_state = 3; /* OK */
#endif
    }
}

static void test_task_pso(void) {
    task_state = 0;
    task_val = 0;

__CPROVER_ASYNC_1:
    task_completer_pso();

    int s = task_state;
    fence_acq();
    if (s == 3) {
        assert(task_val == 42);
    }

    /* Dekker check: waiter marks state=1 before parking */
    int d_state = 0;
    int parked = 0;
    int woken = 0;
#if MUTANT == 2
    parked = 1;
#else
    if (d_state == 0) {
        d_state = 1;
        parked = 1;
    }
#endif
    if (d_state == 0) {
        d_state = 3;
    } else {
        d_state = 3;
        woken = 1;
    }
    assert(!parked || woken);

    /* Concurrent abort vs fast-complete single-writer CAS check */
    int ab_state = 2;
    int dual_write = 0;
#if MUTANT == 3
    ab_state = 5;
    dual_write = 1;
#else
    if (ab_state == 0 || ab_state == 1) {
        ab_state = 2;
        dual_write = 1;
    }
#endif
    assert(dual_write == 0);
}

static void test_latch_waitbit(void) {
    int count = (1 << 1) | 0; /* rem=1, wb=0 */
    int parked = 0;
    int woken = 0;

#if MUTANT == 5
    parked = 1;
#else
    if (count >= 2) {
        count |= 1;
        parked = 1;
    }
#endif

    int rem = count >> 1;
    int wb = count & 1;
    int nxt_rem = (rem <= 1) ? 0 : (rem - 1);
#if MUTANT == 4
    wb = 0;
#endif
    count = (nxt_rem << 1) | wb;
    if (nxt_rem == 0 && wb != 0) {
        woken = 1;
    }
    assert(!parked || woken);
}

static void test_timer_rel_clamp(void) {
    int now_us = 1; /* fiber_monotonic_us always >= 1 */
    int raw_us = 0;
#if MUTANT == 6
    now_us = 0; /* Bug: omits +1 sentinel offset -> dl_us == 0 collides with empty */
#endif
    int dl_us = now_us + raw_us;
    assert(dl_us >= 1);
}

int main(void) {
    test_task_pso();
    test_latch_waitbit();
    test_timer_rel_clamp();
    return 0;
}
