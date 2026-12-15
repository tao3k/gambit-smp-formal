/*
 * Stage M37 (Phase C90) — CBMC (--mm pso) Concurrent Verification Harness
 *
 * Verifies:
 *   S1: Lock-free unbounded channel concurrent send! + close! + recv!
 *       (in-flight close linearizability: never EOF before admitted item delivered;
 *        Dekker seq_cst wakeup: zero lost wakeup).
 *   S2: Direct zero-channel timed await (5-state entry racing completion vs
 *       timeout + stale waiter cleanup allowing next direct waiter).
 *
 * Negative mutants:
 *   -DMUTANT_UCH_EOF_WITH_INFLIGHT
 *   -DMUTANT_UCH_SKIP_DEKKER_WAKE
 *   -DMUTANT_AWAIT_TO_DOUBLE_WAKE
 *   -DMUTANT_AWAIT_TO_STALE_WAITER_BLOCKS_NEXT
 */

#include <assert.h>
#include <stdbool.h>

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *, const char *, const char *, const char *);

static inline void fence_seq(void) {
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}
static inline void fence_rel(void) {
    __CPROVER_fence("WWfence", "", "RWfence", "");
}
static inline void fence_acq(void) {
    __CPROVER_fence("", "RRfence", "RWfence", "");
}
static inline int cas_seq(int *p, int expected, int desired) {
    int ok = 0;
    __CPROVER_atomic_begin();
    fence_seq();
    if (*p == expected) {
        *p = desired;
        ok = 1;
    }
    fence_seq();
    __CPROVER_atomic_end();
    return ok;
}
static inline void inc_atomic(int *p) {
    __CPROVER_atomic_begin();
    *p = *p + 1;
    __CPROVER_atomic_end();
}

/* ==== S1: Lock-Free Unbounded Channel (Dekker + In-Flight Close) ==== */
/* state = (len << 2) | (rx_wait << 1) | closed */
static int uch_state;
static int uch_q_item;   /* 0 = empty, 42 = item present */
static int uch_rx_parked;
static int uch_rx_woken;
static int uch_prod_admitted;
static int uch_cons_got;
static int uch_cons_eof;
static int uch_prod_done;
static int uch_close_done;

static void uch_producer_thread(void) {
    /* Step 1: admit (len += 1) only if closed == 0 */
    int s = uch_state;
    fence_acq();
    if ((s & 1) == 0) {
        if (cas_seq(&uch_state, s, s + 4)) {
            uch_prod_admitted = 1;
            /* Step 2: publish item into lf-queue */
            fence_seq();
            uch_q_item = 42;
            fence_seq();
#ifndef MUTANT_UCH_SKIP_DEKKER_WAKE
            /* Step 3: Dekker check rx_wait (bit 1) */
            if ((uch_state & 2) != 0) {
                uch_rx_woken = 1;
            }
#endif
        }
    }
    fence_rel();
    uch_prod_done = 1;
}

static void uch_closer_thread(void) {
    /* Bounded retry: at most 2 concurrent modifiers (producer + consumer) */
    for (int attempt = 0; attempt < 3; attempt++) {
        int s = uch_state;
        fence_acq();
        if ((s & 1) != 0) break;
        if (cas_seq(&uch_state, s, s | 1)) break;
    }
    fence_seq();
    if ((uch_state & 2) != 0) {
        uch_rx_woken = 1;
    }
    fence_rel();
    uch_close_done = 1;
}

static void verify_unbounded_channel(void) {
    uch_state = 0;
    uch_q_item = 0;
    uch_rx_parked = 0;
    uch_rx_woken = 0;
    uch_prod_admitted = 0;
    uch_cons_got = 0;
    uch_cons_eof = 0;
    uch_prod_done = 0;
    uch_close_done = 0;

    int do_close = nondet_int();
    __CPROVER_assume(do_close == 0 || do_close == 1);

    __CPROVER_ASYNC_1: uch_producer_thread();
    if (do_close) {
        __CPROVER_ASYNC_2: uch_closer_thread();
    } else {
        uch_close_done = 1;
    }

    /* Consumer attempts to park via Dekker: set rx_wait=1 -> seq_cst -> check q & (closed && len==0) */
    int s = uch_state;
    if (cas_seq(&uch_state, s, s | 2)) {
        fence_seq();
        if (uch_q_item == 42) {
            uch_q_item = 0;
            uch_cons_got = 1;
        } else {
            int s2 = uch_state;
            fence_acq();
#ifdef MUTANT_UCH_EOF_WITH_INFLIGHT
            /* BUG: returns EOF when closed==1 even if len > 0 (in-flight producer!) */
            if ((s2 & 1) != 0) {
                uch_cons_eof = 1;
            } else {
                uch_rx_parked = 1;
            }
#else
            if ((s2 & 1) != 0 && (s2 >> 2) == 0) {
                uch_cons_eof = 1;
            } else {
                uch_rx_parked = 1;
            }
#endif
        }
    }

    __CPROVER_assume(uch_prod_done == 1 && uch_close_done == 1);
    fence_acq();

    /* Never return EOF when a producer was admitted and item wasn't delivered */
    if (uch_cons_eof) {
        assert(!uch_prod_admitted || uch_cons_got == 1);
    }
    /* Dekker no-lost-wakeup: if consumer parked and item is sitting in queue, consumer MUST have been woken! */
    if (uch_rx_parked && uch_q_item == 42) {
        assert(uch_rx_woken == 1);
    }
}

/* ==== S2: Direct Zero-Channel Timed Await (5-State Entry + Cleanup) ==== */
static int t_st;
static int t_val;
static int t_waiter;  /* 0=NONE, 1=ENTRY_A, 2=ENTRY_B */
static int a_est;     /* 1=PARKED, 2=COMPLETED, 4=TIMED_OUT */
static int a_wakes;
static int t_comp_done;
static int t_tmr_done;

static void task_complete_thread(void) {
    t_val = 77;
    fence_rel();
    t_st = 1;
    fence_seq();
    if (t_waiter == 1) {
#ifdef MUTANT_AWAIT_TO_DOUBLE_WAKE
        /* BUG: wakes without atomic CAS(1 -> 2) */
        a_est = 2;
        inc_atomic(&a_wakes);
#else
        if (cas_seq(&a_est, 1, 2)) {
            inc_atomic(&a_wakes);
        }
#endif
    }
    fence_rel();
    t_comp_done = 1;
}

static void task_timer_thread(void) {
    if (cas_seq(&a_est, 1, 4)) {
        inc_atomic(&a_wakes);
#ifndef MUTANT_AWAIT_TO_STALE_WAITER_BLOCKS_NEXT
        if (t_waiter == 1) t_waiter = 0;
#endif
    }
    fence_rel();
    t_tmr_done = 1;
}

static void verify_direct_timed_await(void) {
    t_st = 0;
    t_val = 0;
    t_waiter = 1;
    a_est = 1;
    a_wakes = 0;
    t_comp_done = 0;
    t_tmr_done = 0;

    int do_complete = nondet_int();
    __CPROVER_assume(do_complete == 0 || do_complete == 1);

    __CPROVER_ASYNC_3: task_timer_thread();
    if (do_complete) {
        __CPROVER_ASYNC_4: task_complete_thread();
    } else {
        t_comp_done = 1;
    }

    __CPROVER_assume(t_tmr_done == 1 && t_comp_done == 1);
    fence_acq();

    /* Never double-woken */
    assert(a_wakes <= 1);
    /* If timer won and task didn't complete, stale waiter MUST be cleaned up so next waiter fits directly */
    if (!do_complete) {
        assert(a_est == 4);
        assert(t_waiter == 0);
    }
}

int main(void) {
    verify_unbounded_channel();
    verify_direct_timed_await();
    return 0;
}
