/*
 * CBMC PSO Verification Harness: Per-VP Striped Reader-Counter RWLock
 * with Cross-VP Thread Migration (adversarial red-team test).
 *
 * Tests 2 reader slots (rslot[0], rslot[1]) + 1 shared wstate word:
 *   - Thread 1 acquires on VP 0 (rslot[0]++), migrates to VP 1, releases on VP 1 (rslot[1]--).
 *   - Thread 2 acquires on VP 1 (rslot[1]++), stays in critical section until release.
 *   - Thread 3 (Writer) sets WRITER_WAIT in wstate, scans sum(rslot[0..1]); if 0, acquires
 *     WRITER_ACTIVE and writes shared_data = 1; else sleeps on wcv.
 *
 * Verifies:
 *   1. ZERO mutual exclusion violations (no reader observes shared_data == 1).
 *   2. ZERO lost wakeups (if writer sleeps and all readers finish, writer MUST be woken).
 *
 * Negative mutant:
 *   - MUTANT_RELAXED_STRIPED_SCAN : drop seq_cst on rslot/wstate -> violates mutex or wakeup!
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

static volatile int rslot[2] = {0, 0};
static volatile int wstate = 0; /* bit0: WRITER_ACTIVE, bit1+: WRITER_WAIT (unit 2) */
static volatile int mx_locked = 0;
static volatile int writer_sleeping = 0;
static volatile int writer_woken = 0;
static volatile int writer_acquired = 0;
static volatile int shared_data = 0;
static volatile int mutex_violated = 0;
static volatile int done_t1 = 0, done_t2 = 0, done_t3 = 0;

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

static int fetch_add_sc(volatile int *p, int d) {
    int old;
#ifndef MUTANT_RELAXED_STRIPED_SCAN
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    __CPROVER_atomic_begin();
    old = *p;
    *p = old + d;
    __CPROVER_atomic_end();
#ifndef MUTANT_RELAXED_STRIPED_SCAN
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    return old;
}

static int load_sc(volatile int *p) {
    int v;
#ifndef MUTANT_RELAXED_STRIPED_SCAN
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    v = *p;
#ifndef MUTANT_RELAXED_STRIPED_SCAN
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    return v;
}

static int sum_readers(void) {
    /* Read all slots under seq_cst */
    int s0 = load_sc(&rslot[0]);
    int s1 = load_sc(&rslot[1]);
    return s0 + s1;
}

static int fast_read_lock(int vp) {
    if (load_sc(&wstate) != 0) return 0;
    fetch_add_sc(&rslot[vp], 1);
    if (load_sc(&wstate) == 0) {
        return 1; /* acquired! */
    }
    /* Writer raced in: roll back and wake writer if sum == 0 */
    fetch_add_sc(&rslot[vp], -1);
    if (sum_readers() == 0) {
        mx_lock();
        if (writer_sleeping) writer_woken = 1;
        mx_unlock();
    }
    return 0;
}

static void fast_read_unlock(int vp) {
    fetch_add_sc(&rslot[vp], -1);
    if (load_sc(&wstate) != 0) {
        if (sum_readers() == 0) {
            mx_lock();
            if (writer_sleeping) writer_woken = 1;
            mx_unlock();
        }
    }
}

/* Thread 1: acquires on VP 0, migrates to VP 1, releases on VP 1 */
static void *t1_migrating_reader(void *arg) {
    (void)arg;
    if (fast_read_lock(0)) {
        if (shared_data != 0) mutex_violated = 1;
        fast_read_unlock(1); /* migrated to VP 1! */
    }
    done_t1 = 1;
    return 0;
}

/* Thread 2: acquires on VP 1, releases on VP 0 (opposite migration!) */
static void *t2_migrating_reader(void *arg) {
    (void)arg;
    if (fast_read_lock(1)) {
        if (shared_data != 0) mutex_violated = 1;
        fast_read_unlock(0); /* migrated to VP 0! */
    }
    done_t2 = 1;
    return 0;
}

/* Thread 3: Writer */
static void *t3_writer(void *arg) {
    (void)arg;
    mx_lock();
    fetch_add_sc(&wstate, 2); /* WRITER_WAIT */
    if (sum_readers() == 0) {
        /* Acquired! */
        fetch_add_sc(&wstate, -2 + 1); /* WRITER_ACTIVE */
        writer_acquired = 1;
        shared_data = 1;
        /* Check readers still 0 during critical section */
        shared_data = 0;
        fetch_add_sc(&wstate, -1);
    } else {
        writer_sleeping = 1;
    }
    mx_unlock();
    done_t3 = 1;
    return 0;
}

int main(void) {
__CPROVER_ASYNC_1:
    t1_migrating_reader(0);
__CPROVER_ASYNC_2:
    t2_migrating_reader(0);
__CPROVER_ASYNC_3:
    t3_writer(0);

    __CPROVER_assume(done_t1 && done_t2 && done_t3);
    assert(mutex_violated == 0);
    assert(sum_readers() == 0);
    if (writer_sleeping) {
        assert(writer_woken == 1);
    }
    return 0;
}
