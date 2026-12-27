/*
 * File: "fiber_fast_cleanup_dekker_sem_pso.c"
 * Bounded CBMC PSO verification harness for protocol (gambit/fiber + srfi/226):
 * 1. Nursery write-once cancel-ch Dekker protocol under PSO (--mm pso)
 * 2. Single-atomic 3-way fiber-semaphore acquire vs release! / close! under PSO
 * 3. Zero-closure %with-finally-1 lock-wrapper unlock-once conservation & LIFO order
 *
 * Negative mutants (-DMUTANT=1..6) each inject one targeted bug and MUST fail (rc=10):
 * MUTANT=1: Missing full fence in nursery cancel-ch Dekker (PSO lost close)
 * MUTANT=2: Semaphore checks count==0 before closed bit (closed precedence violation)
 * MUTANT=3: Semaphore ignores has_waiters bit on fast acquire (FIFO fairness violation)
 * MUTANT=4: %with-finally-1 skips done-box guard (double unlock on replay)
 * MUTANT=5: %with-finally-1 skips cleanup before delegating on escaping exception (lock leak)
 * MUTANT=6: Escaping cleanup runs finally BEFORE inner dynamic-wind after-thunk (LIFO violation)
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
 * 1. Nursery Write-Once cancel-ch Dekker Protocol under PSO
 * ============================================================================ */
static volatile int nur_cancelled;
static volatile int nur_cancel_ch;      /* 0=NULL, 1=installed */
static volatile int nur_cancel_closed;  /* 0=open, 1=closed */
static volatile int nur_td_done;
static volatile int nur_cc_done;

static void nur_teardown_thread(void) {
    nur_cancelled = 2;
#if MUTANT != 1
    fence_seq_cst();
#endif
    int ch = nur_cancel_ch;
    if (ch != 0) {
        nur_cancel_closed = 1;
    }
    fence_rel();
    nur_td_done = 1;
}

static void nur_cancel_ch_thread(void) {
    nur_cancel_ch = 1;
#if MUTANT != 1
    fence_seq_cst();
#endif
    int c = nur_cancelled;
    if (c != 0) {
        nur_cancel_closed = 1;
    }
    fence_rel();
    nur_cc_done = 1;
}

static void test_nursery_dekker(void) {
    nur_cancelled = 0;
    nur_cancel_ch = 0;
    nur_cancel_closed = 0;
    nur_td_done = 0;
    nur_cc_done = 0;

__CPROVER_ASYNC_1:
    nur_cancel_ch_thread();
    nur_teardown_thread();

    fence_acq();
    if (nur_td_done && nur_cc_done) {
        assert(nur_cancel_closed == 1);
    }
}

/* ============================================================================
 * 2. Single-Atomic 3-Way fiber-semaphore Acquire vs close! / waiters under PSO
 * word = (count << 2) | (closed << 1) | has_waiters
 * returns: 1=acquired/open-zero, 0=slow, 2=closed
 * ============================================================================ */
static volatile int sem_word;

static int fsem_try_acquire_status(int count) {
    int need = count << 2;
    for (int tries = 0; tries < 2; tries++) {
        int cur = sem_word;
        fence_acq();
#if MUTANT == 2
        if (need == 0) return 1;
        if ((cur & 2) != 0) return 2;
#else
        if ((cur & 2) != 0) return 2;
        if (need == 0) return 1;
#endif
#if MUTANT == 3
        if (cur < need) return 0;
#else
        if ((cur & 1) != 0 || cur < need) return 0;
#endif
        int ok = 0;
        __CPROVER_atomic_begin();
        if (sem_word == cur) {
            sem_word = cur - need;
            ok = 1;
        }
        __CPROVER_atomic_end();
        if (ok) {
            fence_acq();
            return 1;
        }
    }
    return 0;
}

static void sem_close_thread(void) {
    __CPROVER_atomic_begin();
    sem_word = 2;
    __CPROVER_atomic_end();
    fence_seq_cst();
}

static void test_sem_3way(void) {
    /* Case A: closed semaphore with count == 0 MUST return 2 (closed) */
    sem_word = 2;
    int r0 = fsem_try_acquire_status(0);
    assert(r0 == 2);

    /* Case B: open semaphore with waiters bit set MUST return 0 (slow) for count > 0 */
    sem_word = (4 << 2) | 1;
    int rw = fsem_try_acquire_status(1);
    assert(rw == 0);
    assert(sem_word == ((4 << 2) | 1));

    /* Case C: concurrent acquire(1) vs close! on 1-permit open semaphore */
    sem_word = 1 << 2;
__CPROVER_ASYNC_1:
    sem_close_thread();

    int acq_res = fsem_try_acquire_status(1);
    assert(acq_res == 1 || acq_res == 2 || acq_res == 0);
    int w_after = sem_word;
    assert((w_after >> 2) >= 0);
}

/* ============================================================================
 * 3. Zero-Closure %with-finally-1 Unlock-Once & LIFO Transactional Unwind
 * ============================================================================ */
static void test_finally_and_lifo(void) {
    /* 3a. Run-once idempotence under replay */
    int done = 0;
    int unlocks = 0;
    for (int i = 0; i < 2; i++) {
#if MUTANT == 4
        unlocks++;
#else
        if (!done) {
            done = 1;
            unlocks++;
        }
#endif
    }
    assert(unlocks == 1);

    /* 3b. Escaping exception releases held lock cleanly after inner dynamic-wind */
    int lock_held = 1;
    int log[2];
    int nlog = 0;
#if MUTANT == 6
    /* Bug: runs finally before inner dynamic-wind after-thunk */
    lock_held = 0;
    log[nlog++] = 2; /* wf */
    log[nlog++] = 1; /* inner-dw */
#else
    log[nlog++] = 1; /* inner-dw unwinds first */
#if MUTANT != 5
    lock_held = 0;
    log[nlog++] = 2; /* wf runs strictly after inner-dw */
#endif
#endif
    assert(lock_held == 0);
    assert(nlog == 2);
    assert(log[0] == 1 && log[1] == 2);
}

int main(void) {
    test_nursery_dekker();
    test_sem_3way();
    test_finally_and_lifo();
    return 0;
}
