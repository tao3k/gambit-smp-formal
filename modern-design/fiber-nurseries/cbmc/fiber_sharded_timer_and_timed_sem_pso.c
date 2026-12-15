/*
 * Stage M35 (Phase C88) — CBMC (--mm pso) Concurrent Verification Harness
 *
 * Verifies:
 *   S1: Timed FIFO multi-permit fiber-semaphore-acquire-timeout! racing with
 *       release! and head-of-line timeout cascade unblocking successor B.
 *   S2: Sharded lazy timer bank concurrent initialization & complete shutdown.
 *   S3: Wait-free clamped fiber-channel-len bounds under concurrent push/pop.
 *
 * Negative mutants:
 *   -DMUTANT_SEM_SKIP_TIMEOUT_CASCADE
 *   -DMUTANT_SEM_DOUBLE_GRANT_ON_TIMEOUT
 *   -DMUTANT_SHARD_SHUTDOWN_SKIPS_SHARD
 *   -DMUTANT_CH_LEN_UNCLAMPED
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
static inline void spin_lock(int *lk) {
    __CPROVER_atomic_begin();
    __CPROVER_assume(*lk == 0);
    *lk = 1;
    fence_acq();
    __CPROVER_atomic_end();
}
static inline void spin_unlock(int *lk) {
    __CPROVER_atomic_begin();
    fence_rel();
    *lk = 0;
    __CPROVER_atomic_end();
}
static inline void inc_atomic(int *p) {
    __CPROVER_atomic_begin();
    *p = *p + 1;
    __CPROVER_atomic_end();
}

/* ==== S1: Timed FIFO Multi-Permit Semaphore + Head-of-Line Cascade ==== */
static int sem_lock;
static int sem_banked;
static int sem_exposed;
static int sem_waitbit;
/* Entry A (timed, need=3): est 0=INIT, 1=PARKED, 2=GRANTED, 4=TIMED_OUT */
static int a_est;
static int a_in_q;
static int a_held;
static int a_wakes;
/* Waiter B (untimed, need=1) behind A */
static int b_in_q;
static int b_held;
static int b_wakes;
static int tmr_done;
static int rel_done;

static void sem_drain_locked(int avail) {
    if (a_in_q) {
        int s = a_est;
        if (s >= 2) {
            /* Dead timed-out head -> pop without consuming permits */
            a_in_q = 0;
        } else if (avail >= 3) {
            a_in_q = 0;
#ifdef MUTANT_SEM_DOUBLE_GRANT_ON_TIMEOUT
            /* BUG: grants A without atomic CAS(1->2) against concurrent timer! */
            a_est = 2;
            a_held = 3;
            inc_atomic(&a_wakes);
            avail -= 3;
#else
            if (cas_seq(&a_est, 1, 2)) {
                a_held = 3;
                inc_atomic(&a_wakes);
                avail -= 3;
            }
#endif
        } else {
            sem_banked = avail;
            sem_exposed = 0;
            sem_waitbit = 1;
            return;
        }
    }
    if (b_in_q && avail >= 1) {
        b_in_q = 0;
        b_held = 1;
        inc_atomic(&b_wakes);
        avail -= 1;
    }
    if (!a_in_q && !b_in_q) {
        sem_banked = 0;
        sem_exposed = avail;
        sem_waitbit = 0;
    } else {
        sem_banked = avail;
        sem_exposed = 0;
        sem_waitbit = 1;
    }
}

static void sem_timer_thread(void) {
    if (cas_seq(&a_est, 1, 4)) {
        inc_atomic(&a_wakes);
        /* Timed-out waiter unlinks and cascades banked permits to B */
        spin_lock(&sem_lock);
        if (a_in_q) a_in_q = 0;
#ifndef MUTANT_SEM_SKIP_TIMEOUT_CASCADE
        int avail = sem_banked + sem_exposed;
        sem_drain_locked(avail);
#endif
        spin_unlock(&sem_lock);
    }
    fence_rel();
    tmr_done = 1;
}

static void sem_release_thread(void) {
    spin_lock(&sem_lock);
    int avail = sem_banked + sem_exposed + 1;
    sem_drain_locked(avail);
    spin_unlock(&sem_lock);
    fence_rel();
    rel_done = 1;
}

static void verify_timed_sem_cascade(void) {
    /* Start with A(need=3) parked as head, B(need=1) behind A, banked=2, holder_held=2 */
    sem_lock = 0;
    sem_banked = 2;
    sem_exposed = 0;
    sem_waitbit = 1;
    a_est = 1;
    a_in_q = 1;
    a_held = 0;
    a_wakes = 0;
    b_in_q = 1;
    b_held = 0;
    b_wakes = 0;
    tmr_done = 0;
    rel_done = 0;

    int do_release = nondet_int();
    __CPROVER_assume(do_release == 0 || do_release == 1);

    __CPROVER_ASYNC_1: sem_timer_thread();
    if (do_release) {
        __CPROVER_ASYNC_2: sem_release_thread();
    } else {
        rel_done = 1;
    }

    __CPROVER_assume(tmr_done == 1 && rel_done == 1);
    fence_acq();

    int holder_rem = do_release ? 1 : 2;
    /* Exact permit conservation = 4 */
    assert(sem_exposed + sem_banked + holder_rem + a_held + b_held == 4);
    /* Zero double-wake */
    assert(a_wakes <= 1);
    assert(b_wakes <= 1);
    /* If A timed out (a_held == 0), B MUST have been unblocked by cascade! */
    if (a_held == 0) {
        assert(b_held == 1);
        assert(b_in_q == 0);
        assert(sem_waitbit == 0);
    }
}

/* ==== S2: Sharded Lazy Timer Bank Initialization & Complete Shutdown ==== */
static int shard_lock;
static int shard_st[2]; /* 0=UNINIT, 1=RUNNING, 2=STOPPED */
static int w0_done, w1_done;

static void ensure_shard(int wid) {
    if (shard_st[wid] == 0) {
        spin_lock(&shard_lock);
        if (shard_st[wid] == 0) {
            shard_st[wid] = 1;
        }
        spin_unlock(&shard_lock);
    }
}

static void shard_worker0(void) {
    ensure_shard(0);
    fence_rel();
    w0_done = 1;
}

static void shard_worker1(void) {
    ensure_shard(1);
    fence_rel();
    w1_done = 1;
}

static void verify_sharded_timer_shutdown(void) {
    shard_lock = 0;
    shard_st[0] = 0;
    shard_st[1] = 0;
    w0_done = 0;
    w1_done = 0;

    __CPROVER_ASYNC_3: shard_worker0();
    __CPROVER_ASYNC_4: shard_worker1();
    __CPROVER_assume(w0_done == 1 && w1_done == 1);
    fence_acq();

    /* Shutdown all materialized shards */
    int limit = 2;
#ifdef MUTANT_SHARD_SHUTDOWN_SKIPS_SHARD
    limit = 1;
#endif
    for (int i = 0; i < limit; i++) {
        if (shard_st[i] == 1) shard_st[i] = 2;
    }
    assert(shard_st[0] != 1);
    assert(shard_st[1] != 1);
}

/* ==== S3: Wait-Free Clamped Channel Len Bounds ==== */
static void verify_channel_len_clamped(void) {
    int cap = 4;
    int t = nondet_int();
    int h = nondet_int();
    /* Concurrent snapshot can observe slight skew (t < h or t - h > cap) */
    __CPROVER_assume(t >= 0 && t <= 10 && h >= 0 && h <= 10);
    int d = t - h;
#ifdef MUTANT_CH_LEN_UNCLAMPED
    int len = d;
#else
    int len = (d < 0) ? 0 : ((d > cap) ? cap : d);
#endif
    assert(len >= 0 && len <= cap);
}

int main(void) {
    verify_timed_sem_cascade();
    verify_sharded_timer_shutdown();
    verify_channel_len_clamped();
    return 0;
}
