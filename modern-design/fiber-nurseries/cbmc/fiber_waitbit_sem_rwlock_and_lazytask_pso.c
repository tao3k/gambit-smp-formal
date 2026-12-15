/*
 * Stage M29 (Phase C82) CBMC --mm pso Verification Harness
 * Scalar-global PSO model (zero pointers/arrays in concurrent paths).
 *
 * Verifies:
 *   S1: Waiter-bit-in-state fiber-semaphore (word = permits*2 | has_waiters):
 *       fast release CAS(0->2) vs concurrent park CAS(0->1) never strands a waiter.
 *   S2: Waiter-bit-in-state writer-fair fiber-rwlock (word = readers*4 | has_waiters*2 | writer):
 *       last-reader unlock (word == 4 vs 6) vs concurrent writer park CAS(4->6)
 *       never strands a waiting writer and preserves strict reader/writer exclusion.
 *   S3: Lazy done-ch + single-waiter fiber-task:
 *       concurrent completion vs late fiber-task-channel materialization always
 *       leaves materialized done-ch closed and wakes any parked single waiter.
 *
 * Negative mutants (all 4 must fail CBMC):
 *   -DMUTANT_SEM_RELEASE_IGNORES_WAITBIT
 *   -DMUTANT_RW_READ_UNLOCK_IGNORES_WAITBIT
 *   -DMUTANT_RW_ALLOW_READ_WITH_WRITER
 *   -DMUTANT_TASK_LATE_CH_NOT_CLOSED
 */

#include <assert.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_rel(void) { __CPROVER_fence("WWfence", "RWfence"); }
static inline void fence_acq(void) { __CPROVER_fence("RRfence", "RWfence"); }

/* --- S1: Waiter-bit-in-state fiber-semaphore --- */
/* Initially 0 permits (1 held by releaser A), 0 waiters: sem_word = 0 */
static int sem_word = 0;
static int sem_wq = 0;
static int sem_spin = 0;
static int sem_b_got = 0;
static int sem_b_done = 0;

static void sem_lock(void) {
    int g = 0;
    for (int i = 0; i < 3 && !g; i++) {
        __CPROVER_atomic_begin();
        if (sem_spin == 0) { sem_spin = 1; g = 1; }
        __CPROVER_atomic_end();
    }
    __CPROVER_assume(g == 1);
    fence_acq();
}
static void sem_unlock(void) { fence_rel(); sem_spin = 0; }

static void s1_releaser_a(void) {
    int fast_ok = 0;
    fence_rel();
    __CPROVER_atomic_begin();
#ifdef MUTANT_SEM_RELEASE_IGNORES_WAITBIT
    /* BUG: adds permit ignoring wait bit (strands parked waiter!) */
    sem_word = (sem_word & ~1) + 2;
    fast_ok = 1;
#else
    if ((sem_word & 1) == 0) {
        sem_word += 2;
        fast_ok = 1;
    }
#endif
    __CPROVER_atomic_end();
    if (!fast_ok) {
        sem_lock();
        if (sem_wq > 0) {
            sem_wq -= 1;
            sem_b_got = 1;
            if (sem_wq == 0) sem_word &= ~1;
        } else {
            sem_word += 2;
        }
        sem_unlock();
    }
}

static void s1_acquirer_b(void) {
    int won = 0;
    __CPROVER_atomic_begin();
    if (sem_word >= 2) { sem_word -= 2; won = 1; }
    __CPROVER_atomic_end();
    if (won) {
        sem_b_got = 1;
        fence_rel();
        sem_b_done = 1;
        return;
    }
    sem_lock();
    int got = 0;
    __CPROVER_atomic_begin();
    if (sem_word >= 2) {
        sem_word -= 2;
        got = 1;
    } else {
        sem_word |= 1;
    }
    __CPROVER_atomic_end();
    if (got) sem_b_got = 1;
    else sem_wq += 1;
    sem_unlock();
    fence_rel();
    sem_b_done = 1;
}

/* --- S2: Waiter-bit-in-state fiber-rwlock --- */
/* Initially 1 reader (Thread A): rw_word = 4 */
static int rw_word = 4;
static int rw_wait_w = 0;
static int rw_spin = 0;
static int rw_w_got = 0;
static int rw_w_done = 0;

static void rw_lock(void) {
    int g = 0;
    for (int i = 0; i < 3 && !g; i++) {
        __CPROVER_atomic_begin();
        if (rw_spin == 0) { rw_spin = 1; g = 1; }
        __CPROVER_atomic_end();
    }
    __CPROVER_assume(g == 1);
    fence_acq();
}
static void rw_unlock(void) { fence_rel(); rw_spin = 0; }

static void s2_reader_a_unlock(void) {
    int fast_ok = 0;
    fence_rel();
    __CPROVER_atomic_begin();
#ifdef MUTANT_RW_READ_UNLOCK_IGNORES_WAITBIT
    /* BUG: decrements reader count to 0 even when rw_word == 6! */
    rw_word -= 4;
    fast_ok = 1;
#else
    if (rw_word >= 4 && rw_word != 6) {
        rw_word -= 4;
        fast_ok = 1;
    }
#endif
    __CPROVER_atomic_end();
    if (!fast_ok) {
        rw_lock();
        if (rw_wait_w > 0) {
            rw_wait_w -= 1;
            rw_w_got = 1;
            rw_word = (rw_wait_w > 0) ? 3 : 1;
        } else {
            rw_word = 0;
        }
        rw_unlock();
    }
}

static void s2_writer_b_lock(void) {
    int won = 0;
    __CPROVER_atomic_begin();
#ifdef MUTANT_RW_ALLOW_READ_WITH_WRITER
    /* BUG: sets writer bit while reader still active! */
    rw_word |= 1;
    won = 1;
#else
    if (rw_word == 0) { rw_word = 1; won = 1; }
#endif
    __CPROVER_atomic_end();
    if (won) {
        assert((rw_word >> 2) == 0);
        rw_w_got = 1;
        fence_rel();
        rw_w_done = 1;
        return;
    }
    rw_lock();
    int got = 0;
    __CPROVER_atomic_begin();
    if (rw_word == 0) {
        rw_word = 1;
        got = 1;
    } else {
        rw_word |= 2;
    }
    __CPROVER_atomic_end();
    if (got) rw_w_got = 1;
    else rw_wait_w += 1;
    rw_unlock();
    fence_rel();
    rw_w_done = 1;
}

/* --- S3: Lazy done-ch + single-waiter fiber-task --- */
static int task_state = 0;
static int task_spin = 0;
static int task_ch_alloc = 0;
static int task_ch_closed = 0;
static int task_ch_done = 0;

static void task_lock(void) {
    int g = 0;
    for (int i = 0; i < 3 && !g; i++) {
        __CPROVER_atomic_begin();
        if (task_spin == 0) { task_spin = 1; g = 1; }
        __CPROVER_atomic_end();
    }
    __CPROVER_assume(g == 1);
    fence_acq();
}
static void task_unlock(void) { fence_rel(); task_spin = 0; }

static void s3_completer(void) {
    fence_rel();
    task_state = 1;
    task_lock();
    int had_ch = task_ch_alloc;
    task_unlock();
    if (had_ch) {
        task_ch_closed = 1;
    }
}

static void s3_channel_getter(void) {
    task_lock();
    task_ch_alloc = 1;
    int done_now = (task_state != 0);
    task_unlock();
#ifndef MUTANT_TASK_LATE_CH_NOT_CLOSED
    if (done_now || task_state != 0) {
        task_ch_closed = 1;
    }
#endif
    fence_rel();
    task_ch_done = 1;
}

int main(void) {
    /* S1: Semaphore */
    __CPROVER_ASYNC_1: s1_acquirer_b();
    s1_releaser_a();
    if (sem_b_done) {
        fence_acq();
        assert(sem_b_got == 1);
        assert(sem_wq == 0);
    }

    /* S2: RWLock */
    __CPROVER_ASYNC_2: s2_writer_b_lock();
    s2_reader_a_unlock();
    /* Never both writer and active reader */
    assert(!((rw_word & 1) != 0 && (rw_word >> 2) > 0));
    if (rw_w_done) {
        fence_acq();
        assert(rw_w_got == 1);
        assert(rw_wait_w == 0);
        assert((rw_word & 1) == 1);
    }

    /* S3: Lazy done-ch task */
    __CPROVER_ASYNC_3: s3_channel_getter();
    s3_completer();
    if (task_ch_done) {
        fence_acq();
        assert(task_ch_alloc == 1);
        assert(task_ch_closed == 1);
    }

    return 0;
}
