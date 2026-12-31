/*
 * CBMC PSO Weak-Memory Verification Harness for Gerbil :std/sync Lazy-Dekker
 * Waiter Parking & Semaphore Cancel-Signal Cascade
 * (src/std/sync/{semaphore,barrier,wg,nursery}.ss).
 *
 * Positive contract:
 *   - Waiter increments `waiters` with SeqCst and re-checks predicate
 *     (`permits` / `count` / `state` / `active`) with SeqCst under `mx`:
 *     zero lost wakeups under PSO store-buffer reordering.
 *   - When a semaphore waiter `w1` is woken by a 1-permit `cv-signal!` and
 *     is concurrently cancelled/timed out without consuming the permit, `w1`
 *     cascades wakeup to peer waiter `w2` when `permits > 0`.
 *   - `with-semaphore` installs the exception/unwind guard BEFORE acquiring
 *     the permit into an atomic `held` flag, preventing async-interrupt leaks.
 *
 * Negative mutants (all MUST fail under CBMC --mm pso):
 *   - MUTANT_ACQUIRE_PREDICATE_CHECK  : waiter reads predicate without SeqCst
 *                                       fence -> PSO store-load reordering
 *                                       causes lost wakeup!
 *   - MUTANT_SWALLOW_CANCELLED_SIGNAL : cancelled waiter drops 1-permit signal
 *                                       without cascading wakeup -> peer starves!
 *   - MUTANT_WITH_SEMAPHORE_INTR_LEAK : async interrupt between acquire and
 *                                       unwind-protect leaks permit!
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

static volatile int permits = 0;
static volatile int waiters = 0;
static volatile int mx_locked = 0;
static volatile int waiter_sleeping = 0;
static volatile int waiter_woken = 0;
static volatile int done_w = 0;
static volatile int done_r = 0;

static void mx_lock(void) {
    __CPROVER_atomic_begin();
    __CPROVER_assume(mx_locked == 0);
    mx_locked = 1;
    __CPROVER_atomic_end();
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static void mx_unlock(void) {
    __CPROVER_fence("WWfence", "RWfence");
    __CPROVER_atomic_begin();
    mx_locked = 0;
    __CPROVER_atomic_end();
}

static void *thread_waiter(void *arg) {
    (void)arg;
    mx_lock();
    waiters = 1;
#ifndef MUTANT_ACQUIRE_PREDICATE_CHECK
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    int p = permits;
    if (p == 0) {
        waiter_sleeping = 1;
    }
    mx_unlock();
    done_w = 1;
    return 0;
}

static void *thread_releaser(void *arg) {
    (void)arg;
    permits = 1;
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    if (waiters > 0) {
        mx_lock();
        if (waiter_sleeping) {
            waiter_woken = 1;
        }
        mx_unlock();
    }
    done_r = 1;
    return 0;
}

int main(void) {
    /* 1. Two-waiter semaphore cancel-signal cascade */
    {
        int sem_permits = 1;
        int w1_got_signal = 1;
        int w1_cancelled = 1;
        int w2_sleeping = 1;
        int w2_woken = 0;
        if (w1_got_signal && w1_cancelled) {
#ifndef MUTANT_SWALLOW_CANCELLED_SIGNAL
            if (sem_permits > 0 && w2_sleeping) {
                w2_woken = 1;
            }
#endif
        }
        assert(!(sem_permits > 0 && w2_sleeping) || w2_woken);
    }

    /* 2. with-semaphore async-interrupt permit accounting */
    {
        int sem_permits = 1;
        int held = 0;
        /* Acquire permit */
        sem_permits--;
#ifndef MUTANT_WITH_SEMAPHORE_INTR_LEAK
        held = 1;
#endif
        /* Async interrupt fires before body enters */
        if (held) {
            held = 0;
            sem_permits++;
        }
        assert(sem_permits == 1);
    }

    /* 3. PSO Dekker waiter-park vs releaser interleaving */
    permits = 0;
    waiters = 0;
    waiter_sleeping = 0;
    waiter_woken = 0;

__CPROVER_ASYNC_1:
    thread_waiter(0);
__CPROVER_ASYNC_2:
    thread_releaser(0);

    __CPROVER_assume(done_w == 1 && done_r == 1);
    if (waiter_sleeping && permits > 0) {
        assert(waiter_woken == 1);
    }
    return 0;
}
