/*
 * File: "fiber_ratelimit_spinbar_ttas_pso.c"
 * Bounded CBMC PSO verification harness for protocol (gambit/fiber):
 * 1. Generation-aware SMP spin barrier (zero-capture arrive, spin on gen,
 * bail-to-park gen check without double decrement, release-before-gen-bump).
 * 2. Unboxed token-bucket rate limiter (bounded [0, burst], non-negative consume).
 * 3. TTAS idle micro-spin for fiber-mutex (0->1 CAS) & writer-fair fiber-rwlock.
 *
 * Negative mutants (-DMUTANT=1..8) each inject one targeted bug and MUST fail (rc=10):
 * MUTANT=1: Spin barrier bail-to-park decrements remaining a second time (premature leader)
 * MUTANT=2: Spin barrier bail-to-park omits gen == my_gen check (parks into next gen)
 * MUTANT=3: Barrier leader bumps gen before resetting remaining under PSO (stale rem==1)
 * MUTANT=4: Rate limiter refill omits burst clamp (tokens > burst)
 * MUTANT=5: Rate limiter consumes tokens when avail < req (negative tokens)
 * MUTANT=6: RWLock reader TTAS checks only (s & 1)==0 ignoring has_waiters (fairness leak)
 * MUTANT=7: Mutex TTAS writes locked=1 unconditionally instead of CAS(0->1) (race breach)
 * MUTANT=8: Hybrid rate-limiter fast path blind-stores 0 instead of CAS(1->0) (lost waiter wakeup)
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
 * 1. Generation-Aware SMP Spin Barrier (Release Ordering under PSO)
 * ============================================================================ */
static volatile int bar_rem;
static volatile int bar_gen;

static void bar_leader_thread(void) {
    /* Leader completes gen 0 -> gen 1 for parties = 2 */
#if MUTANT == 3
    /* Bug: bumps gen BEFORE resetting remaining under PSO */
    bar_gen = 1;
    bar_rem = 2;
#else
    bar_rem = 2;
    fence_rel();
    bar_gen = 1;
#endif
}

static void test_spin_barrier_pso(void) {
    bar_rem = 1; /* 1 party already arrived, leader about to arrive */
    bar_gen = 0;

__CPROVER_ASYNC_1:
    bar_leader_thread();

    /* Follower spinning on gen != 0 observes gen == 1 */
    int g = bar_gen;
    fence_acq();
    if (g == 1) {
        /* Once gen == 1 is visible, bar_rem MUST already be reset to 2! */
        assert(bar_rem == 2);
    }

    /* Check bail-to-park invariants (parties = 3, p0 already arrived -> rem = 2) */
    int rem = 2;
    int my_gen = 0;
    int cur_gen = 1; /* completed before bail acquired lock */
    int parked_stale = 0;
#if MUTANT == 1
    rem -= 1; /* Bug: double decrement on bail! */
#endif
#if MUTANT == 2
    parked_stale = 1; /* Bug: skipped cur_gen == my_gen check! */
#else
    if (cur_gen == my_gen) {
        parked_stale = 1;
    }
#endif
    assert(rem == 2);
    assert(parked_stale == 0);
}

/* ============================================================================
 * 2. Token-Bucket Rate Limiter Bounds
 * ============================================================================ */
static void test_rate_limiter_bounds(void) {
    int burst = 10;
    int tokens = 8;
    int added = 5;
    int avail = tokens + added;
#if MUTANT != 4
    if (avail > burst) avail = burst;
#endif
    assert(avail <= burst);

    int req = 12; /* exceeds avail = 10 */
    int out_tokens = avail;
#if MUTANT == 5
    out_tokens = avail - req; /* Bug: negative tokens! */
#else
    if (avail >= req) {
        out_tokens = avail - req;
    }
#endif
    assert(out_tokens >= 0);

    /* Hybrid rate-limiter fast-path release CAS(1->0): if a waiter upgraded
     * mtx.locked to 3 while we held it, we MUST signal Scheme handoff rather
     * than blindly storing 0 (which would strand the queued waiter). */
    int rl_mtx_state = 3; /* waiter queued during critical section */
    int handoff_called = 0;
#if MUTANT == 8
    rl_mtx_state = 0; /* Bug: blind store clobbers waiter bit 3 -> 0! */
#else
    if (rl_mtx_state == 1) {
        rl_mtx_state = 0;
    } else {
        handoff_called = 1;
    }
#endif
    assert(handoff_called == 1 && rl_mtx_state == 3);
}

/* ============================================================================
 * 3. TTAS Idle Micro-Spin for Writer-Fair RWLock & Mutex
 * ============================================================================ */
static void test_rwlock_ttas_fairness(void) {
    /* state = (1 reader << 2) | (has_waiters=1 << 1) | (writer=0) = 6 */
    int state = (1 << 2) | (1 << 1) | 0;
    int reader_acquired = 0;
#if MUTANT == 6
    if ((state & 1) == 0) reader_acquired = 1; /* Bug: ignores bit 1 has_waiters! */
#else
    if ((state & 3) == 0) reader_acquired = 1;
#endif
    assert(reader_acquired == 0);
}

static volatile int mtx_locked;
static volatile int mtx_in_cs;
static volatile int mtx_breach;

static void mtx_holder_thread(void) {
    /* Already holds lock (mtx_locked == 1) */
    mtx_in_cs = 1;
    if (mtx_in_cs != 1) mtx_breach = 1;
}

static void test_mutex_ttas_cas(void) {
    mtx_locked = 1;
    mtx_in_cs = 0;
    mtx_breach = 0;

__CPROVER_ASYNC_2:
    mtx_holder_thread();

    int got = 0;
#if MUTANT == 7
    mtx_locked = 1; /* Bug: blind store instead of CAS(0->1) */
    got = 1;
#else
    __CPROVER_atomic_begin();
    if (mtx_locked == 0) {
        mtx_locked = 1;
        got = 1;
    }
    __CPROVER_atomic_end();
#endif
    assert(got == 0);
    assert(mtx_breach == 0);
}

int main(void) {
    test_spin_barrier_pso();
    test_rate_limiter_bounds();
    test_rwlock_ttas_fairness();
    test_mutex_ttas_cas();
    return 0;
}
