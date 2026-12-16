/*
 * File: "fiber_timer_hysteresis_promise_ctok_pso.c"
 * Bounded CBMC PSO verification harness for protocol (gambit/fiber):
 * 1. Timer-wheel 5ms grace-window hysteresis & embedded atomic node CAS(0->1).
 * 2. 5-state waiter-bit fiber-promise release/acquire publication under PSO.
 * 3. 3-state waiter/child-bit fiber-cancel-token Dekker wake & child cascade.
 *
 * Negative mutants (-DMUTANT=1..7) each inject one targeted bug and MUST fail (rc=10):
 * MUTANT=1: Grace-window schedule omits dl < wdl check (short timer misses deadline)
 * MUTANT=2: Embedded timer node fire vs cancel omits atomic CAS(0->1) (double claim)
 * MUTANT=3: fiber-promise fast deliver stores state=3 before val under PSO (stale val)
 * MUTANT=4: fiber-promise waiter parks without CAS(0->1) (lost wakeup)
 * MUTANT=5: fiber-cancel-token child attaches without marking WATCHED(1) (missed cascade)
 * MUTANT=6: fiber-cancel-token fast cancel overwrites WATCHED(1)->2 skipping lock (lost wake)
 * MUTANT=7: Monotonic remaining-us omits non-negative clamp when dl_us < now_us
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

/* ============================================================================
 * 1. Timer Grace-Window Hysteresis & Embedded Node Claim
 * ============================================================================ */
static volatile int node_state;
static volatile int node_claims;

static void timer_cancel_thread(void) {
#if MUTANT == 2
    if (node_state == 0) {
        node_state = 1;
        node_claims += 1;
    }
#else
    __CPROVER_atomic_begin();
    if (node_state == 0) {
        node_state = 1;
        node_claims += 1;
    }
    __CPROVER_atomic_end();
#endif
}

static void test_timer_hysteresis_and_claim(void) {
    /* Grace window: sleeping until wdl = now + 5000, short timer arrives at now + 1000 */
    int now = 10000;
    int wdl = now + 5000;
    int short_dl = now + 1000;
    int woke_thread = 0;
#if MUTANT == 1
    /* Bug: only wakes on wdl == 0, ignoring short_dl < wdl! */
    if (wdl == 0) woke_thread = 1;
#else
    if (wdl == 0 || (wdl > 0 && short_dl < wdl)) woke_thread = 1;
#endif
    assert(woke_thread == 1);

    /* Non-negative rem_us clamp when deadline already passed */
    int expired_dl = now - 50;
    int rem_us = expired_dl - now;
#if MUTANT != 7
    if (rem_us < 0) rem_us = 0;
#endif
    assert(rem_us >= 0);

    /* Embedded node fire vs cancel mutual exclusion */
    node_state = 0;
    node_claims = 0;
__CPROVER_ASYNC_1:
    timer_cancel_thread();

#if MUTANT == 2
    if (node_state == 0) {
        node_state = 1;
        node_claims += 1;
    }
#else
    __CPROVER_atomic_begin();
    if (node_state == 0) {
        node_state = 1;
        node_claims += 1;
    }
    __CPROVER_atomic_end();
#endif
    assert(node_claims <= 1);
}

/* ============================================================================
 * 2. 5-State Waiter-Bit fiber-promise under PSO
 * ============================================================================ */
static volatile int prom_state;
static volatile int prom_val;

static void prom_deliver_pso(void) {
    int won = 0;
    __CPROVER_atomic_begin();
    if (prom_state == 0) {
        prom_state = 2; /* WRITING */
        won = 1;
    }
    __CPROVER_atomic_end();
    if (won) {
#if MUTANT == 3
        prom_state = 3;
        prom_val = 77;
#else
        prom_val = 77;
        fence_rel();
        prom_state = 3;
#endif
    }
}

static void test_promise_pso(void) {
    prom_state = 0;
    prom_val = 0;
__CPROVER_ASYNC_2:
    prom_deliver_pso();

    int s = prom_state;
    fence_acq();
    if (s == 3) {
        assert(prom_val == 77);
    }

    int d_state = 0;
    int parked = 0;
    int woken = 0;
#if MUTANT == 4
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
}

/* ============================================================================
 * 3. 3-State Waiter/Child-Bit fiber-cancel-token
 * ============================================================================ */
static void test_ctok_watched_bit(void) {
    int c_state = 0;
    int child_attached = 0;
    int child_cancelled = 0;

#if MUTANT == 5
    /* Bug: child attaches without upgrading c_state 0 -> 1 */
    child_attached = 1;
#else
    if (c_state == 0) c_state = 1;
    child_attached = 1;
#endif

    /* Cancel attempts fast CAS(0 -> 2); falls back to locked cascade if c_state == 1 */
#if MUTANT == 6
    /* Bug: fast cancel blindly transitions c_state -> 2 skipping locked cascade */
    c_state = 2;
#else
    if (c_state == 0) {
        c_state = 2;
    } else if (c_state == 1) {
        c_state = 2;
        if (child_attached) child_cancelled = 1;
    }
#endif
    assert(!child_attached || child_cancelled);
}

int main(void) {
    test_timer_hysteresis_and_claim();
    test_promise_pso();
    test_ctok_watched_bit();
    return 0;
}
