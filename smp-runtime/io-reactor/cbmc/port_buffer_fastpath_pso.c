/*
 * CBMC PSO Weak-Memory Verification Harness for Gambit SMP Port Buffer-Hit
 * Fast Path (include/_gambit/gvm_operations_flonum.h.in: ___PORT_FAST_TRY_ENTER,
 * ___PEEKCHAR1P / ___READCHAR1P / ___WRITECHAR2P).
 *
 * Positive contracts verified under PSO store buffers:
 *   1. Multi-processor active path (`wb_solo_lease == 0`):
 *      - Slow-path port operations (refill, close-port, timeout mutation) acquire
 *        `macro-port-mutex-lock!`, setting `btq_owner = SLOW_OWNER` under the
 *        mutex's low-level spinlock `mx_spin`.
 *      - SMP fast-path buffer hit acquires `mx_spin`, verifies
 *        `btq_owner == OWNER_NOT_ABANDONED` and `rlo < rhi`, reads `rbuf[rlo]`
 *        and advances `rlo`, then releases `mx_spin`.
 *      - Guarantees strict mutual exclusion with concurrent slow-path `close-port`
 *        and concurrent fast-path readers: never reads a closed/reset buffer
 *        and never double-reads the same `rlo` slot.
 *   2. Solo-mutator lease lockless fast path (`wb_solo_lease == 1`):
 *      - When all peer processors are parked (`untimed_idle_count == 1`), `P0`
 *        acquires `solo_lease_owner = 0` with a full SeqCst barrier and re-verifies
 *        `untimed_idle_count == 1` before setting `wb_solo_lease = 1`.
 *      - While `wb_solo_lease == 1`, `P0` reads `rbuf[rlo]` and advances `rlo`
 *        with zero atomic lock on `mx_spin`, checking only
 *        `btq_owner == OWNER_NOT_ABANDONED` (which still protects against
 *        green threads on `P0` holding the port mutex).
 *      - Any waking peer `P1` decrements `untimed_idle_count`, executes a full
 *        SeqCst barrier, and blocks in the Dekker exit gate until `P0` executes
 *        a full SeqCst barrier and releases `solo_lease_owner = -1`.
 *      - Guarantees `P1` observes `P0`'s relaxed `rlo` update and never races
 *        `close-port` or concurrent `rlo` access with `P0`'s lockless fast path.
 *
 * Negative mutants (all MUST fail under CBMC --mm pso):
 *   - MUTANT_SKIP_MUTEX_LOCK_SMP       : active SMP fast path omits `mx_spin` ->
 *                                        concurrent readers duplicate `rlo` or
 *                                        read after `close-port`.
 *   - MUTANT_SKIP_OWNER_CHECK          : fast path acquires `mx_spin` but skips
 *                                        `btq_owner == OWNER_NOT_ABANDONED` ->
 *                                        races with slow-path `close-port`.
 *   - MUTANT_SKIP_SOLO_LEASE_DEKKER_GATE: waking peer skips the solo-lease Dekker
 *                                        exit gate while `P0` holds `wb_solo_lease`
 *                                        -> races with `P0`'s lockless fast path.
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

#define OWNER_NOT_ABANDONED 0
#define OWNER_SLOW_THREAD   1

/* Scenario 1: Active multi-processor SMP fast path */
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

/* Scenario 2: Solo-mutator lease lockless fast path + Dekker wake handoff */
static volatile int s2_untimed_idle = 1;
static volatile int s2_solo_lease_owner = -1;
static volatile int s2_wb_solo_lease_p0 = 0;
static volatile int s2_rlo = 0;
static volatile int s2_rhi = 2;
static volatile int s2_closed = 0;
static volatile int s2_rbuf[2] = { 71, 72 };
static volatile int s2_p0_val = -1;
static volatile int s2_p1_val = -1;
static volatile int s2_saw_closed = 0;
static volatile int s2_p0_done = 0;
static volatile int s2_p1_done = 0;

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

static void *thread_close_port(void *arg) {
    (void)arg;
    spin_lock();
    __CPROVER_assume(btq_owner == OWNER_NOT_ABANDONED);
    btq_owner = OWNER_SLOW_THREAD;
    spin_unlock();

    port_closed = 1;
    rhi = 0;
    rlo = 0;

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

static void *thread_solo_p0(void *arg) {
    (void)arg;
    /* ___vm_try_acquire_solo_lease */
    if (s2_untimed_idle == 1) {
        int acquired = 0;
        __CPROVER_atomic_begin();
        if (s2_solo_lease_owner == -1) {
            s2_solo_lease_owner = 0;
            acquired = 1;
        }
        __CPROVER_atomic_end();
        if (acquired) {
            __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
            if (s2_untimed_idle == 1) {
                s2_wb_solo_lease_p0 = 1;

                /* Lockless ___READCHAR1P under wb_solo_lease_ != 0 */
                if (s2_rlo < s2_rhi) {
                    if (s2_closed) s2_saw_closed = 1;
                    s2_p0_val = s2_rbuf[s2_rlo];
                    s2_rlo = s2_rlo + 1;
                }

                /* ___vm_revoke_solo_lease_self */
                s2_wb_solo_lease_p0 = 0;
                __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
                s2_solo_lease_owner = -1;
            } else {
                __CPROVER_fence("WWfence", "RWfence");
                s2_solo_lease_owner = -1;
            }
        }
    }
    s2_p0_done = 1;
    return 0;
}

static void *thread_waking_p1(void *arg) {
    (void)arg;
    /* ___vm_work_park_wait_if_unchanged unpark path */
    __CPROVER_atomic_begin();
    s2_untimed_idle = s2_untimed_idle - 1;
    __CPROVER_atomic_end();
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

#ifndef MUTANT_SKIP_SOLO_LEASE_DEKKER_GATE
    /* Dekker exit gate: block unpark until solo_lease_owner < 0 */
    __CPROVER_assume(s2_solo_lease_owner < 0);
    __CPROVER_fence("RRfence", "RWfence");
#endif

    /* After waking, P1 either performs a port read or closes the port */
    if (nondet_int()) {
        if (s2_rlo < s2_rhi) {
            s2_p1_val = s2_rbuf[s2_rlo];
            s2_rlo = s2_rlo + 1;
        }
    } else {
        s2_closed = 1;
        s2_rhi = 0;
        s2_rlo = 0;
    }
    s2_p1_done = 1;
    return 0;
}

int main(void) {
    if (nondet_int()) {
__CPROVER_ASYNC_1:
        thread_fast_reader1(0);
__CPROVER_ASYNC_2:
        thread_fast_reader2(0);
__CPROVER_ASYNC_3:
        thread_close_port(0);

        __CPROVER_assume(done_fast1 == 1 && done_fast2 == 1 && done_close == 1);
        assert(saw_closed_read == 0);
        if (read_val_1 != -1 && read_val_2 != -1) {
            assert(read_val_1 != read_val_2);
        }
    } else {
__CPROVER_ASYNC_4:
        thread_solo_p0(0);
__CPROVER_ASYNC_5:
        thread_waking_p1(0);

        __CPROVER_assume(s2_p0_done == 1 && s2_p1_done == 1);
        /* Solo-lease fast reader never observes closed/reset buffer from waking peer */
        assert(s2_saw_closed == 0);
        /* Waking peer never consumes the same rlo slot as solo-lease reader */
        if (s2_p0_val != -1 && s2_p1_val != -1) {
            assert(s2_p0_val != s2_p1_val);
        }
    }
    return 0;
}
