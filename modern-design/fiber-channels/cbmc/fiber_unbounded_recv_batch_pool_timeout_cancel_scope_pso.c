/*
 * Stage M41 (Phase C94): CBMC (--mm pso) Concurrent Verification Harness
 *
 * Verifies under weak store-buffer ordering (--mm pso):
 *   S1: Blocking & timed batched unbounded receive Dekker handshake & 5-state entry
 *       (-DMUTANT_SKIP_DEKKER_FENCE catches lost wakeup),
 *   S2: No premature EOF while admitted items are in flight
 *       (-DMUTANT_SKIP_PREMATURE_EOF_GUARD catches premature EOF),
 *   S3: Bounded fiber-pool submit-timeout! vs fiber-pool-close! pending barrier
 *       (-DMUTANT_POOL_LEAK_PENDING_ON_TIMEOUT catches pending leak / close deadlock),
 *   S4: with-fiber-cancel-timeout timer/parent-cancel/exit-detach race safety
 *       (-DMUTANT_SKIP_PARENT_DETACH catches parent-children leak on scope exit).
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
    if (*p == expected) { *p = desired; ok = 1; }
    fence_seq();
    __CPROVER_atomic_end();
    return ok;
}
static inline void add_acqrel(int *p, int delta) {
    __CPROVER_atomic_begin();
    fence_rel();
    *p = *p + delta;
    fence_acq();
    __CPROVER_atomic_end();
}
static inline void sub_acqrel(int *p, int delta) {
    __CPROVER_atomic_begin();
    fence_rel();
    *p = *p - delta;
    fence_acq();
    __CPROVER_atomic_end();
}

/* ==== S1 & S2: Unbounded Recv-Batch Dekker + 5-State Timed Entry + EOF Guard ==== */
/* uch_state = (len << 2) | (rx_wait << 1) | closed */
static int uch_state = 0;
static int uch_q_count = 0;
static int uch_rx_in_q = 0;
static int uch_est = 0;      /* 0=ARMING, 1=PARKED, 2=WOKEN, 3=EARLY_WOKEN, 4=TIMED_OUT */
static int uch_wakes = 0;
static int uch_rx_got = 0;
static int uch_rx_eof = 0;
static int uch_rx_done = 0;
static int uch_prod_done = 0;
static int uch_do_timeout = 0;

static void uch_claim_timed(void) {
    for (int i = 0; i < 3; i++) {
        fence_acq();
        int s = uch_est;
        if (s == 1) {
            if (cas_seq(&uch_est, 1, 2)) {
                add_acqrel(&uch_wakes, 1);
                return;
            }
        } else if (s == 0) {
            if (cas_seq(&uch_est, 0, 3)) {
                return;
            }
        } else {
            return;
        }
    }
}

static void uch_timeout_timed(void) {
    for (int i = 0; i < 3; i++) {
        fence_acq();
        int s = uch_est;
        if (s == 1) {
            if (cas_seq(&uch_est, 1, 4)) {
                add_acqrel(&uch_wakes, 1);
                return;
            }
        } else if (s == 0) {
            if (cas_seq(&uch_est, 0, 4)) {
                return;
            }
        } else {
            return;
        }
    }
}

static void uch_producer_batch_thread(void) {
    /* Admit 2 items in one atomic CAS, then enqueue both */
    int admitted = 0;
    for (int i = 0; i < 3; i++) {
        fence_acq();
        int s = uch_state;
        if ((s & 1) != 0) break;
        if (cas_seq(&uch_state, s, s + (2 << 2))) {
            admitted = 1;
            break;
        }
    }
    if (admitted) {
        /* Plain store to queue count before Dekker fence (weak PSO exposes reordering!) */
        uch_q_count = 2;
#ifndef MUTANT_SKIP_DEKKER_FENCE
        fence_seq();
#endif
        int st_after = uch_state;
        if ((st_after & 2) != 0) {
            int had_waiter = 0;
            __CPROVER_atomic_begin();
            had_waiter = uch_rx_in_q;
            if (had_waiter) uch_rx_in_q = 0;
            __CPROVER_atomic_end();
            if (had_waiter) {
                uch_claim_timed();
            }
        }
    }
    fence_rel();
    uch_prod_done = 1;
}

static void uch_receiver_batch_timeout_thread(void) {
    /* Slow path: set rx_wait bit (2), Dekker fence, recheck queue & closed */
    int set_ok = 0;
    for (int i = 0; i < 3; i++) {
        int s = uch_state;
        if ((s & 2) != 0) {
            fence_seq();
            set_ok = 1;
            break;
        }
        if (cas_seq(&uch_state, s, s | 2)) {
            set_ok = 1;
            break;
        }
    }
    if (!set_ok) {
        uch_rx_done = 1;
        return;
    }

    int got = 0;
    int parked = 0;
    __CPROVER_atomic_begin();
    int qc = uch_q_count;
    int st = uch_state;
    if (qc > 0) {
        got = qc;
        uch_q_count = 0;
    } else {
#ifdef MUTANT_SKIP_PREMATURE_EOF_GUARD
        if ((st & 1) != 0) {
            uch_rx_eof = 1;
        } else {
            uch_rx_in_q = 1;
            parked = 1;
        }
#else
        if ((st & 1) != 0 && (st >> 2) == 0) {
            uch_rx_eof = 1;
        } else {
            uch_rx_in_q = 1;
            parked = 1;
        }
#endif
    }
    __CPROVER_atomic_end();

    if (got > 0) {
        sub_acqrel(&uch_state, got << 2);
        uch_rx_got = got;
        fence_rel();
        uch_rx_done = 1;
        return;
    }
    if (!parked) {
        fence_rel();
        uch_rx_done = 1;
        return;
    }

    if (cas_seq(&uch_est, 0, 1)) {
        if (uch_do_timeout) {
            uch_timeout_timed();
        }
    }
    fence_rel();
    uch_rx_done = 1;
}

static void verify_uch_recv_batch_dekker(void) {
    uch_do_timeout = nondet_int();
    __CPROVER_assume(uch_do_timeout == 0 || uch_do_timeout == 1);

    __CPROVER_ASYNC_1: uch_producer_batch_thread();
    uch_receiver_batch_timeout_thread();

    fence_seq();
    if (uch_prod_done == 1 && uch_rx_done == 1) {
        /* If timer didn't fire, receiver MUST NOT stay parked (est == 1) forever! */
        if (uch_do_timeout == 0) {
            assert(uch_rx_got > 0 || uch_est == 2 || uch_est == 3);
        }
        /* Single-wake invariant on 5-state timed entry */
        assert(uch_wakes <= 1);
    }
}

static void verify_uch_no_premature_eof(void) {
    /* Producer admitted 1 item (len=1) and closed BEFORE enqueue completed */
    uch_state = (1 << 2) | 1;
    uch_q_count = 0;
    uch_do_timeout = 1;
    fence_seq();

    uch_receiver_batch_timeout_thread();
    fence_seq();
    /* Must NEVER observe EOF while admitted len == 1 */
    assert(uch_rx_eof == 0);
}

/* ==== S3: Bounded Worker Pool submit-timeout! vs fiber-pool-close! ==== */
static int pool_closed = 0;
static int pool_pending = 0;
static int pool_q_len = 1;
static int pool_q_closed = 0;
static int pool_submitted = 1;
static int pool_sub_done = 0;
static int pool_timed_out = 0;

static void pool_submit_timeout_thread(void) {
    int open = 0;
    __CPROVER_atomic_begin();
    if (pool_closed == 0) {
        pool_pending = pool_pending + 1;
        open = 1;
    }
    __CPROVER_atomic_end();

    if (open) {
        fence_seq();
        /* qch MUST NOT close while pending > 0 */
        assert(pool_q_closed == 0);
        if (!pool_timed_out) {
            __CPROVER_atomic_begin();
            if (pool_q_len == 0) {
                pool_q_len = pool_q_len + 1;
                pool_submitted = pool_submitted + 1;
            }
            __CPROVER_atomic_end();
        }
        /* with-finally cleanup */
#ifdef MUTANT_POOL_LEAK_PENDING_ON_TIMEOUT
        if (!pool_timed_out) {
            sub_acqrel(&pool_pending, 1);
        }
#else
        sub_acqrel(&pool_pending, 1);
#endif
    }
    fence_rel();
    pool_sub_done = 1;
}

static void pool_close_thread(void) {
    __CPROVER_atomic_begin();
    pool_closed = 1;
    __CPROVER_atomic_end();
}

static void verify_pool_submit_timeout_close(void) {
    pool_timed_out = nondet_int();
    __CPROVER_assume(pool_timed_out == 0 || pool_timed_out == 1);

    __CPROVER_ASYNC_1: pool_close_thread();
    pool_submit_timeout_thread();

    fence_seq();
    if (pool_sub_done == 1) {
        /* Once submitter returns, pending MUST drop to 0 so close! can seal qch */
        assert(pool_pending == 0);
        if (pool_closed == 1 && pool_pending == 0) {
            pool_q_closed = 1;
        }
    }
}

/* ==== S4: with-fiber-cancel-timeout Timer / Parent Cancel / Scope Exit ==== */
static int sc_parent_cancelled = 0;
static int sc_child_attached = 1;
static int sc_child_cancelled = 0;
static int sc_timer_st = 0; /* 0=ACTIVE, 1=FIRED_OR_CANCELLED */
static int sc_timer_fires = 0;
static int sc_timer_done = 0;
static int sc_do_parent = 0;

static void sc_timer_thread(void) {
    if (cas_seq(&sc_timer_st, 0, 1)) {
        add_acqrel(&sc_timer_fires, 1);
        sc_child_cancelled = 1;
        fence_rel();
    }
    fence_rel();
    sc_timer_done = 1;
}

static void sc_parent_cancel_thread(void) {
    int had_child = 0;
    __CPROVER_atomic_begin();
    if (sc_parent_cancelled == 0) {
        sc_parent_cancelled = 1;
        had_child = sc_child_attached;
        sc_child_attached = 0;
    }
    __CPROVER_atomic_end();
    if (had_child) {
        sc_child_cancelled = 1;
        fence_rel();
    }
}

static void sc_scope_exit(void) {
    cas_seq(&sc_timer_st, 0, 1);
#ifndef MUTANT_SKIP_PARENT_DETACH
    __CPROVER_atomic_begin();
    sc_child_attached = 0;
    __CPROVER_atomic_end();
#endif
}

static void verify_cancel_timeout_scope(void) {
    sc_do_parent = nondet_int();
    __CPROVER_assume(sc_do_parent == 0 || sc_do_parent == 1);

    __CPROVER_ASYNC_1: sc_timer_thread();
    if (sc_do_parent) {
        sc_parent_cancel_thread();
    }
    sc_scope_exit();

    fence_seq();
    if (sc_timer_done == 1) {
        assert(sc_timer_fires <= 1);
        assert(sc_timer_st == 1);
        assert(sc_child_attached == 0);
        if (!sc_do_parent) {
            assert(sc_parent_cancelled == 0);
        }
        if (sc_timer_fires == 1) {
            assert(sc_child_cancelled == 1);
        }
    }
}

int main(void) {
    fence_seq();
    int mode = nondet_int();
    __CPROVER_assume(mode >= 0 && mode <= 3);
    if (mode == 0) {
        verify_uch_recv_batch_dekker();
    } else if (mode == 1) {
        verify_uch_no_premature_eof();
    } else if (mode == 2) {
        verify_pool_submit_timeout_close();
    } else {
        verify_cancel_timeout_scope();
    }
    return 0;
}
