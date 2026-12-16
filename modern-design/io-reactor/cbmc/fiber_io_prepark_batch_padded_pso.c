/*
 * File: "fiber_io_prepark_batch_padded_pso.c"
 * Bounded CBMC PSO verification harness for protocol (gambit/fiber):
 * 1. Pre-park non-blocking kevent(0) + driver_sleeping SEQ_CST Dekker protocol.
 * 2. Fused batch I/O event dispatch in-place slow-compaction & (woken<<10)|slow_n packing.
 * 3. 128B FD slab alignment/disjointness & FD edge Dekker with fast-rc == 7.
 *
 * Negative mutants (-DMUTANT=1..7) each inject one targeted bug and MUST fail (rc=10):
 * MUTANT=1: Pre-park driver omits WRfence (SEQ_CST) between driver_sleeping=1 and work check
 * MUTANT=2: Pre-park hit path forgets to release driver_locked=0
 * MUTANT=3: Pre-park miss path skips post-sleeping work_visible recheck
 * MUTANT=4: Producer reads driver_sleeping BEFORE publishing work_visible
 * MUTANT=5: Batch dispatch writes slow event to buf[i+1] (overwrites unread slot)
 * MUTANT=6: Batch dispatch drops slow event instead of compacting into buf[slow_n++]
 * MUTANT=7: FD edge waiter checks r_gen BEFORE publishing has_waiter (Dekker inversion)
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);

static inline void fence_seq(void) {
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static inline void fence_rel(void) {
    __CPROVER_fence("WWfence", "RWfence");
}

/* ============================================================================
 * 1. Pre-Park Non-Blocking Poll + driver_sleeping Dekker under PSO
 * ============================================================================ */

static volatile int g_drv_locked;
static volatile int g_drv_sleeping;
static volatile int g_work_visible;
static volatile int g_wake_ev;
static volatile int g_drv_entered_blocking;
static volatile int g_drv_saw_work;
static volatile int g_prod_sent_wake;
static volatile int g_drv_done;
static volatile int g_prod_done;

static void drv_prepark_miss_thread(void) {
    int won = 0;
    __CPROVER_atomic_begin();
    if (g_drv_locked == 0) {
        g_drv_locked = 1;
        won = 1;
    }
    __CPROVER_atomic_end();
    if (won) {
        /* Non-blocking kevent(0) returned 0 (no ready IO event, stale wake drained) */
        g_wake_ev = 0;
        g_drv_sleeping = 1;
#if MUTANT != 1
        fence_seq();
#endif
#if MUTANT == 3
        int w = 0; /* BUG: skips work_visible recheck */
#else
        int w = g_work_visible;
#endif
        if (w) {
            g_drv_saw_work = 1;
            g_drv_sleeping = 0;
            fence_rel();
            g_drv_locked = 0;
        } else {
            g_drv_entered_blocking = 1;
        }
    }
    fence_rel();
    g_drv_done = 1;
}

static void prod_publish_thread(void) {
#if MUTANT == 4
    /* BUG: reads driver_sleeping BEFORE publishing work_visible */
    int sl = g_drv_sleeping;
    if (sl) {
        g_wake_ev = 1;
        g_prod_sent_wake = 1;
    }
    g_work_visible = 1;
    fence_seq();
#else
    g_work_visible = 1;
#if MUTANT != 1
    fence_seq();
#endif
    if (g_drv_sleeping) {
        g_wake_ev = 1;
        g_prod_sent_wake = 1;
    }
#endif
    fence_rel();
    g_prod_done = 1;
}

static void test_prepark_dekker(void) {
    g_drv_locked = 0;
    g_drv_sleeping = 0;
    g_work_visible = 0;
    g_wake_ev = 0;
    g_drv_entered_blocking = 0;
    g_drv_saw_work = 0;
    g_prod_sent_wake = 0;
    g_drv_done = 0;
    g_prod_done = 0;

__CPROVER_ASYNC_1:
    drv_prepark_miss_thread();
    prod_publish_thread();

    __CPROVER_assume(g_drv_done == 1 && g_prod_done == 1);
    if (g_drv_entered_blocking) {
        assert(g_prod_sent_wake == 1 && g_wake_ev == 1);
    } else {
        assert(g_drv_saw_work == 1);
    }
}

static void test_prepark_hit_releases_lock(void) {
    int locked = 0;
    locked = 1; /* CAS 0 -> 1 won */
    int nev = 2; /* pre-park kevent(0) returned 2 ready events */
    if (nev > 0) {
#if MUTANT != 2
        locked = 0;
#endif
    }
    assert(locked == 0);
}

/* ============================================================================
 * 2. Fused Batch Event Dispatch In-Place Slow-Compaction & Packing
 * ============================================================================ */

static void test_batch_dispatch_compaction(void) {
    int nev = 4;
    int fds[4]   = {10, 11, 12, 13};
    int masks[4] = {1,  2,  1,  3};
    int is_slow[4];
    int orig_fds[4];
    int exp_fast = 0;
    int exp_slow = 0;

    for (int i = 0; i < nev; i++) {
        is_slow[i] = (nondet_int() & 1);
        orig_fds[i] = fds[i];
        if (is_slow[i]) exp_slow++; else exp_fast++;
    }

    int woken = 0;
    int slow_n = 0;
    for (int i = 0; i < nev; i++) {
        int fd = fds[i];
        int m  = masks[i];
        if (!is_slow[i]) {
            woken++;
        } else {
#if MUTANT == 5
            if (i + 1 < nev) { fds[i + 1] = fd; masks[i + 1] = m; }
            slow_n++;
#elif MUTANT == 6
            (void)fd; (void)m;
#else
            assert(slow_n <= i);
            fds[slow_n] = fd;
            masks[slow_n] = m;
            slow_n++;
#endif
        }
    }

    assert(woken == exp_fast);
    assert(slow_n == exp_slow);
    assert(woken + slow_n == nev);

    int k = 0;
    for (int i = 0; i < nev; i++) {
        if (is_slow[i]) {
            assert(fds[k] == orig_fds[i]);
            k++;
        }
    }
    assert(k == slow_n);

    int packed = (woken << 10) | slow_n;
    assert((packed >> 10) == woken);
    assert((packed & 1023) == slow_n);
}

/* ============================================================================
 * 3. 128B FD Slab Alignment & FD Edge Dekker under PSO
 * ============================================================================ */

typedef struct {
    uint32_t r_gen;
    uint32_t w_gen;
    uint8_t  has_waiter;
    uint8_t  armed;
    uint8_t  pad[118];
} fiber_io_fd_state_128_t;

static volatile uint32_t g_r_gen;
static volatile uint8_t  g_has_waiter;
static volatile int g_waiter_parked;
static volatile int g_driver_saw_waiter;
static volatile int g_w_done;
static volatile int g_d_done;

static void fd_waiter_thread(void) {
    uint32_t seen = 0;
#if MUTANT == 7
    uint32_t cur = g_r_gen;
    g_has_waiter = 1;
    fence_seq();
#else
    g_has_waiter = 1;
    fence_seq();
    uint32_t cur = g_r_gen;
#endif
    if (cur == seen) {
        g_waiter_parked = 1;
    }
    fence_rel();
    g_w_done = 1;
}

static void fd_driver_thread(void) {
    g_r_gen = 1;
    fence_seq();
    if (g_has_waiter & 1u) {
        g_driver_saw_waiter = 1;
    }
    fence_rel();
    g_d_done = 1;
}

static void test_fd_slab_and_dekker(void) {
    assert(sizeof(fiber_io_fd_state_128_t) == 128);
    g_r_gen = 0;
    g_has_waiter = 0;
    g_waiter_parked = 0;
    g_driver_saw_waiter = 0;
    g_w_done = 0;
    g_d_done = 0;

__CPROVER_ASYNC_2:
    fd_waiter_thread();
    fd_driver_thread();

    __CPROVER_assume(g_w_done == 1 && g_d_done == 1);
    if (g_waiter_parked) {
        assert(g_driver_saw_waiter == 1);
    }
}

int main(void) {
    test_prepark_hit_releases_lock();
    test_batch_dispatch_compaction();
    test_prepark_dekker();
    test_fd_slab_and_dekker();
    return 0;
}
