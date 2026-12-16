/*
 * File: "fiber_watch_dekker_unbounded_ldadd_pool_pso.c"
 * Bounded CBMC PSO verification harness for protocol (gambit/fiber):
 * 1. fiber-watch zero-convoy Dekker waiter queue + release snapshot publish under PSO.
 * 2. fiber-watch close re-read preserving final unseen update before EOF.
 * 3. fiber-unbounded-channel wait-free ldaddal (+4) admission & closed-bit rollback.
 * 4. fiber-pool lock-free packed (pending << 1) | closed admission & drain-before-close.
 *
 * Negative mutants (-DMUTANT=1..7) each inject one targeted bug and MUST fail (rc=10):
 * MUTANT=1: fiber-watch Dekker parker omits seq_cst fence under PSO (lost wakeup)
 * MUTANT=2: fiber-watch writer publishes state before release-storing snap (PSO stale read)
 * MUTANT=3: fiber-watch close path skips snap re-read after observing closed (drops update)
 * MUTANT=4: fiber-unbounded-channel ldadd skips closed-bit check (admits after close)
 * MUTANT=5: fiber-unbounded-channel ldadd rollback omits sub(4) (leaks len > 0)
 * MUTANT=6: fiber-pool ldadd(+2) skips closed-bit rollback (leaks pending > 0)
 * MUTANT=7: fiber-pool-close! closes qch before pending drains to 0 (send-after-close)
 */

#include <assert.h>

#ifndef MUTANT
#define MUTANT 0
#endif

static inline void fence_seq_cst(void) {
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static inline void fence_rel(void) {
    __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acq(void) {
    __CPROVER_fence("RRfence", "RWfence");
}

/* ============================================================================
 * 1. fiber-watch Dekker Waiter Queue & Release Snapshot Publish under PSO
 * ============================================================================ */
static volatile int w_snap_ver;
static volatile int w_state;    /* (ver << 1) | closed */
static volatile int w_sel_cnt;
static volatile int w_prod_saw_waiter;
static volatile int w_prod_done;
static volatile int w_sub_parked;

static void watch_producer_thread(void) {
#if MUTANT == 2
    /* Bug: publishes state BEFORE snapshot without release fence */
    w_state = 2; /* ver = 1 */
    w_snap_ver = 1;
#else
    w_snap_ver = 1;
    fence_rel();
    w_state = 2; /* ver = 1 */
#endif
#if MUTANT != 1
    fence_seq_cst();
#endif
    w_prod_saw_waiter = (w_sel_cnt > 0);
    fence_rel();
    w_prod_done = 1;
}

static void test_watch_dekker_and_snap_pso(void) {
    w_snap_ver = 0;
    w_state = 0;
    w_sel_cnt = 0;
    w_prod_saw_waiter = 0;
    w_prod_done = 0;
    w_sub_parked = 0;

__CPROVER_ASYNC_1:
    watch_producer_thread();

    /* Subscriber Dekker park under sel-lock */
    w_sel_cnt = 1;
#if MUTANT != 1
    fence_seq_cst();
#endif
    int s = w_state;
    fence_acq();
    if ((s >> 1) == 0 && (s & 1) == 0) {
        w_sub_parked = 1;
    } else {
        /* Saw state advance -> snap_ver MUST already be >= 1! */
        int sv = w_snap_ver;
        assert(sv >= 1);
    }

    if (w_prod_done) {
        fence_acq();
        assert(!(w_sub_parked && !w_prod_saw_waiter));
    }
}

/* ============================================================================
 * 2. fiber-watch Close Path Preserves Final Unseen Update Before EOF
 * ============================================================================ */
static void test_watch_close_drain(void) {
    int seen = 0;
    int snap_ver = 1;
    int closed = 1;
    int returned_eof = 0;
#if MUTANT == 3
    if (closed) returned_eof = 1;
#else
    if (closed) {
        if (snap_ver <= seen) returned_eof = 1;
    }
#endif
    assert(returned_eof == 0);
}

/* ============================================================================
 * 3. fiber-unbounded-channel Wait-Free ldaddal (+4) Admission & Rollback
 * ============================================================================ */
static void test_uch_ldadd_admit_rollback(void) {
    int state = 1; /* len = 0, rx_wait = 0, closed = 1 */
    int admitted = 0;

    /* Optimistic fetch_add(+4) racing with close */
    int old = state;
    state += 4;
#if MUTANT == 4
    admitted = 1;
#else
    if ((old & 1) != 0) {
#if MUTANT != 5
        state -= 4;
#endif
        admitted = 0;
    } else {
        admitted = 1;
    }
#endif
    assert(admitted == 0);
    assert((state >> 2) == 0);
    assert((state & 1) == 1);
}

/* ============================================================================
 * 4. fiber-pool Packed (pending << 1) | closed Admission & Drain-Before-Close
 * ============================================================================ */
static void test_pool_packed_close_drain(void) {
    /* Case A: submitter races with closed=1 -> must rollback pending to 0 */
    int pstate = 1; /* pending=0, closed=1 */
    int old = pstate;
    pstate += 2;
    int admitted = 0;
    if ((old & 1) != 0) {
#if MUTANT != 6
        pstate -= 2;
#endif
        admitted = 0;
    } else {
        admitted = 1;
    }
    assert(admitted == 0);
    assert((pstate >> 1) == 0);

    /* Case B: close! waits for pending == 0 before closing qch */
    int inflight_pending = 1;
    int qch_closed = 0;
#if MUTANT == 7
    qch_closed = 1; /* Bug: closes qch while inflight_pending == 1 */
#else
    if (inflight_pending == 0) {
        qch_closed = 1;
    }
#endif
    assert(!(qch_closed && inflight_pending > 0));
}

int main(void) {
    test_watch_dekker_and_snap_pso();
    test_watch_close_drain();
    test_uch_ldadd_admit_rollback();
    test_pool_packed_close_drain();
    return 0;
}
