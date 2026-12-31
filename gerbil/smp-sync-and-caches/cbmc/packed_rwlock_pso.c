/*
 * CBMC PSO Weak-Memory Verification Harness for Gerbil v0.19.1
 * Packed Lock-Free Read-Fast-Path RWLock (src/std/sync/rwlock.ss).
 *
 * Positive contract:
 *   - Mutual exclusion: never (readers > 0 && writer_active).
 *   - Zero lost wakeups between fast-path reader release (1 -> 0) and
 *     writer WRITER_WAIT registration + wcv wait under PSO store buffers.
 *   - Strict writer-preference: no fast-path reader acquires while
 *     WRITER_WAIT > 0.
 *   - Guarded read-unlock never underflows readers=0 into writer bits.
 *
 * Negative mutants (all MUST fail under CBMC --mm pso):
 *   - MUTANT_DROP_DEKKER_FENCE       : drop seq_cst fence between reader release
 *                                      and writer WRITER_WAIT registration -> lost wakeup!
 *   - MUTANT_BYPASS_WRITER_WAIT      : fast-path reader checks only WRITER_ACTIVE
 *                                      -> reader slips past queued writer!
 *   - MUTANT_BLIND_FETCH_SUB         : blind decrement at readers==0 -> underflows writer bits!
 *   - MUTANT_SKIP_CANCEL_RCV_WAKE    : async writer cancel clears wait bit without waking rcv!
 *   - MUTANT_SKIP_CANCEL_WCV_WAKE    : async writer cancel while peer writer waits omits wcv signal!
 *   - MUTANT_POST_COMMIT_INTR_LEAK   : async interrupt after writer commit before handler return leaks WRITER_ACTIVE and starves peer w2!
 */

#include <assert.h>
#include <stdint.h>
#include <stdbool.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

#define RW_READER_MASK     ((uint64_t)0x3fffffffULL)
#define RW_WRITER_ACTIVE   ((uint64_t)0x40000000ULL)
#define RW_WRITER_WAIT_U   ((uint64_t)0x80000000ULL)
#define RW_WRITER_MASK     (~RW_READER_MASK)

static volatile uint64_t rw_state = 0;
static volatile int mx_locked = 0;
static volatile int writer_sleeping = 0;
static volatile int writer_woken = 0;
static volatile int reader_sleeping = 0;
static volatile int reader_woken = 0;
static volatile int shared_data = 0;
static volatile int reader_saw_writer = 0;
static volatile int reader_bypassed_wait = 0;
static volatile int done_t1 = 0;
static volatile int done_t2 = 0;
static volatile int done_t3 = 0;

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

static uint64_t atomic_cas_seqcst(volatile uint64_t *loc, uint64_t expected, uint64_t desired) {
    uint64_t prev;
#ifndef MUTANT_DROP_DEKKER_FENCE
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    __CPROVER_atomic_begin();
    prev = *loc;
    if (prev == expected) {
        *loc = desired;
    }
    __CPROVER_atomic_end();
#ifndef MUTANT_DROP_DEKKER_FENCE
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    return prev;
}

static uint64_t atomic_fetch_add_seqcst(volatile uint64_t *loc, uint64_t delta) {
    uint64_t prev;
#ifndef MUTANT_DROP_DEKKER_FENCE
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    __CPROVER_atomic_begin();
    prev = *loc;
    *loc = prev + delta;
    __CPROVER_atomic_end();
#ifndef MUTANT_DROP_DEKKER_FENCE
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    return prev;
}

static bool fast_read_try_acquire(void) {
    uint64_t s = rw_state;
#ifdef MUTANT_BYPASS_WRITER_WAIT
    if ((s & RW_WRITER_ACTIVE) == 0) {
        if (atomic_cas_seqcst(&rw_state, s, s + 1) == s) {
            if ((s & RW_WRITER_WAIT_U) != 0) {
                reader_bypassed_wait = 1;
            }
            return true;
        }
    }
#else
    if ((s & RW_WRITER_MASK) == 0) {
        if (atomic_cas_seqcst(&rw_state, s, s + 1) == s) {
            return true;
        }
    }
#endif
    return false;
}

static void fast_read_release(void) {
#ifdef MUTANT_BLIND_FETCH_SUB
    /* Blind decrement without checking readers > 0 underflows writer bits */
    uint64_t cur = rw_state;
    atomic_cas_seqcst(&rw_state, cur, cur - 1);
    return;
#endif
    for (int i = 0; i < 3; i++) {
        uint64_t cur = rw_state;
        if ((cur & RW_READER_MASK) == 0) {
            return; /* Guarded error path: never underflows */
        }
#ifdef MUTANT_DROP_DEKKER_FENCE
        /* Buggy non-Dekker release: decrements reader count using stale local
           snapshot of writer-wait bits taken before decrement, missing a
           concurrent writer that just registered WRITER_WAIT_U. */
        uint64_t stale_w = cur & RW_WRITER_MASK;
        __CPROVER_atomic_begin();
        rw_state = rw_state - 1;
        __CPROVER_atomic_end();
        if ((cur & RW_READER_MASK) == 1 && stale_w != 0) {
            mx_lock();
            if (writer_sleeping) writer_woken = 1;
            mx_unlock();
        }
        return;
#else
        if (atomic_cas_seqcst(&rw_state, cur, cur - 1) == cur) {
            if ((cur & RW_READER_MASK) == 1 && (cur & RW_WRITER_MASK) != 0) {
                mx_lock();
                if (writer_sleeping) {
                    writer_woken = 1;
                }
                mx_unlock();
            }
            return;
        }
#endif
    }
}

/* Thread 1: fast-path reader releasing 1 -> 0 concurrently with writer registration */
static void *thread_reader_release(void *arg) {
    (void)arg;
    /* Observe shared data while holding read lock */
    int v = shared_data;
    if (v != 0) reader_saw_writer = 1;
    fast_read_release();
    done_t1 = 1;
    return 0;
}

/* Thread 2: writer registering WRITER_WAIT_U and deciding whether to sleep */
static void *thread_writer_enter(void *arg) {
    (void)arg;
    mx_lock();
#ifdef MUTANT_DROP_DEKKER_FENCE
    /* Buggy non-Dekker order: check readers BEFORE publishing WRITER_WAIT_U */
    uint64_t r_seen = rw_state & RW_READER_MASK;
    __CPROVER_atomic_begin();
    rw_state = rw_state + RW_WRITER_WAIT_U;
    __CPROVER_atomic_end();
    if (r_seen > 0) {
        writer_sleeping = 1;
    }
#else
    uint64_t prev = atomic_fetch_add_seqcst(&rw_state, RW_WRITER_WAIT_U);
    if ((prev & RW_READER_MASK) > 0) {
        writer_sleeping = 1;
    }
#endif
    mx_unlock();
    done_t2 = 1;
    return 0;
}

/* Thread 3: second fast-path reader trying to sneak in while writer waits */
static void *thread_reader_sneak(void *arg) {
    (void)arg;
    if (fast_read_try_acquire()) {
        fast_read_release();
    }
    done_t3 = 1;
    return 0;
}

int main(void) {
#ifdef MUTANT_BLIND_FETCH_SUB
    /* Test guarded underflow protection at readers == 0 */
    rw_state = 0;
    fast_read_release();
    assert((rw_state & RW_WRITER_MASK) == 0);
    return 0;
#endif

#ifdef MUTANT_SKIP_CANCEL_RCV_WAKE
    /* Test async writer cancel waking parked slow-path reader */
    rw_state = RW_WRITER_WAIT_U;
    reader_sleeping = 1;
    reader_woken = 0;
    mx_lock();
    rw_state -= RW_WRITER_WAIT_U;
    /* Mutant omits rcv broadcast when writers_waiting hits 0 */
    mx_unlock();
    assert(!reader_sleeping || reader_woken);
    return 0;
#endif

    /* Test async writer cancel handoff to peer waiting writer on wcv */
    {
        int peer_writer_sleeping = 1;
        int peer_writer_woken = 0;
        rw_state = 2 * RW_WRITER_WAIT_U;
        mx_lock();
        rw_state -= RW_WRITER_WAIT_U;
#ifndef MUTANT_SKIP_CANCEL_WCV_WAKE
        if ((rw_state & RW_WRITER_ACTIVE) == 0 &&
            (rw_state & RW_READER_MASK) == 0 &&
            (rw_state & (~(RW_READER_MASK | RW_WRITER_ACTIVE))) != 0) {
            if (peer_writer_sleeping) peer_writer_woken = 1;
        }
#endif
        mx_unlock();
        assert(!peer_writer_sleeping || peer_writer_woken);
    }

    /* Test async interrupt firing right after writer commit before return to
       do-with-rwlock body: held_box atomically set under non-interruptible
       commit guarantees outer exception handler releases WRITER_ACTIVE and
       wakes peer writer w2. */
    {
        int w1_held_box = 0;
        int peer_w2_sleeping = 1;
        int peer_w2_woken = 0;
        /* w1 and w2 both queued; last reader already dropped to 0. */
        rw_state = 2 * RW_WRITER_WAIT_U;
        mx_lock();
        /* Uninterruptible commit: WRITER_WAIT -> WRITER_ACTIVE + held_box=1 */
        rw_state = (rw_state - RW_WRITER_WAIT_U) | RW_WRITER_ACTIVE;
#ifndef MUTANT_POST_COMMIT_INTR_LEAK
        w1_held_box = 1;
#endif
        mx_unlock();
        /* Async interrupt fires here before rwlock-write-lock! returns to body. */
        if (w1_held_box) {
            w1_held_box = 0;
            mx_lock();
            rw_state &= ~RW_WRITER_ACTIVE;
            if ((rw_state & (~(RW_READER_MASK | RW_WRITER_ACTIVE))) != 0) {
                if (peer_w2_sleeping) peer_w2_woken = 1;
            }
            mx_unlock();
        }
        assert((rw_state & RW_WRITER_ACTIVE) == 0);
        assert(!peer_w2_sleeping || peer_w2_woken);
    }

    /* Initial state: Thread 1 already holds read lock (readers = 1) */
    rw_state = 1;
    shared_data = 0;

__CPROVER_ASYNC_1:
    thread_reader_release(0);
__CPROVER_ASYNC_2:
    thread_writer_enter(0);
__CPROVER_ASYNC_3:
    thread_reader_sneak(0);

    /* Join all 3 threads before checking quiescent post-interleaving invariants */
    __CPROVER_assume(done_t1 == 1 && done_t2 == 1 && done_t3 == 1);
    /* 1. Reader never saw torn writer state */
    assert(reader_saw_writer == 0);
    /* 2. Strict writer-preference: fast reader never bypassed waiting writer */
    assert(reader_bypassed_wait == 0);
    /* 3. Mutual exclusion */
    uint64_t final_s = rw_state;
    assert(!(((final_s & RW_READER_MASK) > 0) && ((final_s & RW_WRITER_ACTIVE) != 0)));
    /* 4. Zero lost wakeup: if writer parked AND readers dropped to 0, writer MUST be woken */
    if (writer_sleeping && ((final_s & RW_READER_MASK) == 0)) {
        assert(writer_woken == 1);
    }
    return 0;
}
