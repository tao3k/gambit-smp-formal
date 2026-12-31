/*
 * CBMC PSO Weak-Memory Verification Harness for Gambit SMP Port Buffer-Hit
 * Fast Path (lib/_io.scm: ##read-char1 / ##peek-char1 / ##read-u8 / ##write-char).
 *
 * Positive contract:
 *   - Slow-path port operations (refill, close-port, timeout mutation) acquire
 *     `macro-port-mutex-lock!`, setting `btq_owner = SLOW_OWNER` under the
 *     mutex's low-level spinlock `mx_spin`.
 *   - SMP fast-path buffer hit (`p > 1`) acquires ONLY `mx_spin` (1 atomic,
 *     avoiding thread-lock + BTQ doubly-linked list mutation), verifies
 *     `btq_owner == NOT_ABANDONED` and `rlo < rhi`, reads `rbuf[rlo]` and
 *     advances `rlo`, then releases `mx_spin`.
 *   - Guarantees strict mutual exclusion with concurrent slow-path refill /
 *     `close-port` and concurrent fast-path readers under PSO store buffers:
 *     never reads a closed/reset buffer (`closed == 1`) and never double-reads
 *     the same `rlo` slot.
 *
 * Negative mutants (all MUST fail under CBMC --mm pso):
 *   - MUTANT_SKIP_MUTEX_LOCK_SMP : fast path omits `mx_spin` under p > 1 ->
 *                                  concurrent readers duplicate `rlo` or read
 *                                  after `close-port`!
 *   - MUTANT_SKIP_OWNER_CHECK    : fast path acquires `mx_spin` but skips
 *                                  `btq_owner == NOT_ABANDONED` -> races with
 *                                  slow-path refill/close holding port mutex!
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

#define OWNER_NOT_ABANDONED 0
#define OWNER_SLOW_THREAD   1

static volatile int mx_spin = 0;
static volatile int btq_owner = OWNER_NOT_ABANDONED;
static volatile int rlo = 0;
static volatile int rhi = 2;
static volatile int port_closed = 0;
static volatile int rbuf[2] = { 65, 66 };

static volatile int read_val_1 = -1;
static volatile int read_val_2 = -1;
static volatile int saw_closed_read = 0;
static volatile int done_fast1 = 0;
static volatile int done_fast2 = 0;
static volatile int done_close = 0;

static void spin_lock(void) {
    __CPROVER_atomic_begin();
    __CPROVER_assume(mx_spin == 0);
    mx_spin = 1;
    __CPROVER_atomic_end();
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static void spin_unlock(void) {
    __CPROVER_fence("WWfence", "RWfence");
    __CPROVER_atomic_begin();
    mx_spin = 0;
    __CPROVER_atomic_end();
}

static int fast_read_char_smp(void) {
    int c = -1;
#ifndef MUTANT_SKIP_MUTEX_LOCK_SMP
    spin_lock();
#endif
#ifdef MUTANT_SKIP_OWNER_CHECK
    if (rlo < rhi) {
        if (port_closed) saw_closed_read = 1;
        c = rbuf[rlo];
        rlo = rlo + 1;
    }
#else
    if (btq_owner == OWNER_NOT_ABANDONED && rlo < rhi) {
        if (port_closed) saw_closed_read = 1;
        c = rbuf[rlo];
        rlo = rlo + 1;
    }
#endif
#ifndef MUTANT_SKIP_MUTEX_LOCK_SMP
    spin_unlock();
#endif
    return c;
}

/* Slow-path close-port: locks port mutex (sets btq_owner), clears buffer & marks closed */
static void *thread_close_port(void *arg) {
    (void)arg;
    /* macro-port-mutex-lock! */
    spin_lock();
    __CPROVER_assume(btq_owner == OWNER_NOT_ABANDONED);
    btq_owner = OWNER_SLOW_THREAD;
    spin_unlock();

    /* Critical section under port mutex (mx_spin is released while btq_owner != 0) */
    port_closed = 1;
    rhi = 0;
    rlo = 0;

    /* macro-port-mutex-unlock! */
    spin_lock();
    btq_owner = OWNER_NOT_ABANDONED;
    spin_unlock();

    done_close = 1;
    return 0;
}

static void *thread_fast_reader1(void *arg) {
    (void)arg;
    read_val_1 = fast_read_char_smp();
    done_fast1 = 1;
    return 0;
}

static void *thread_fast_reader2(void *arg) {
    (void)arg;
    read_val_2 = fast_read_char_smp();
    done_fast2 = 1;
    return 0;
}

int main(void) {
__CPROVER_ASYNC_1:
    thread_fast_reader1(0);
__CPROVER_ASYNC_2:
    thread_fast_reader2(0);
__CPROVER_ASYNC_3:
    thread_close_port(0);

    __CPROVER_assume(done_fast1 == 1 && done_fast2 == 1 && done_close == 1);
    /* 1. Fast path never observed closed/reset buffer */
    assert(saw_closed_read == 0);
    /* 2. Concurrent fast-path readers never consumed the same buffer index */
    if (read_val_1 != -1 && read_val_2 != -1) {
        assert(read_val_1 != read_val_2);
    }
    return 0;
}
