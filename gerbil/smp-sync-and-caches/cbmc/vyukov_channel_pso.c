/*
 * CBMC PSO Verification Harness: Lock-Free Bounded Channel
 * (Vyukov MPMC Ring Buffer + Packed Tail [pos|overflow|closed] + Dekker SeqCst
 *  Lazy Waiter Parking)
 *
 * Uses scalar globals (no pointer dereference across threads, required by CBMC
 * --mm pso concurrency soundness).
 *
 * Models `src/std/sync/channel.ss` with CAP = 2 slots under PSO (--mm pso):
 *   - tail_word packs `(pos << 2) | (overflow << 1) | closed`:
 *       bit 0 (1): CLOSED_BIT
 *       bit 1 (2): OVERFLOW_BIT
 *       bits 2+  : monotonic producer ticket `pos`
 *   - Thread 1 (Producer): `channel-put(11)` + Dekker SeqCst wake check on `recv_waiters`.
 *   - Thread 2 (Consumer): `channel-get()` + Dekker slow path (`mx_lock`, `recv_waiters++`
 *     SeqCst, recheck ring/overflow/closed, park on `recv_cv`) + close drain.
 *   - Thread 3 (Adversary): nondeterministically chooses either `channel-close()`
 *     (sets CLOSED_BIT in tail_word under mx) OR `channel-sync()` overflow push
 *     (sets OVERFLOW_BIT in tail_word under mx + pushes overflow_item = 22).
 *
 * Verifies under --mm pso:
 *   1. ZERO lost wakeups (if consumer sleeps while item/close/overflow occurred -> woken).
 *   2. ZERO premature EOF / lost items after close (if consumer sees EOF -> prod_committed == 0).
 *   3. ZERO FIFO inversions under overflow (if both commit -> prod_commit_ts < overflow_set_ts).
 *   4. ZERO GC slot retention (empty ring implies slot0 == 0 && slot1 == 0).
 *
 * Negative Mutants (all MUST fail verification with rc=10):
 *   - MUTANT_DROP_DEKKER_FENCE  : drops SeqCst fence in Dekker handshake -> lost wakeup under PSO!
 *   - MUTANT_UNPACKED_CLOSE     : checks separate closed_flag before tail-CAS -> lost item after EOF!
 *   - MUTANT_UNPACKED_OVERFLOW  : checks separate overflow_flag before tail-CAS -> FIFO inversion!
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

#define CAP 2
#define CLOSED_BIT 1
#define OVERFLOW_BIT 2
#define POS_STEP 4

static volatile int slot0 = 0, slot1 = 0;
static volatile int seq0 = 0, seq1 = 1;
static volatile int head_pos = 0;
static volatile int tail_word = 0; /* (pos << 2) | (overflow << 1) | closed */

#ifdef MUTANT_UNPACKED_CLOSE
static volatile int separate_closed = 0;
#endif
#ifdef MUTANT_UNPACKED_OVERFLOW
static volatile int separate_overflow = 0;
#endif

static volatile int overflow_item = 0; /* 0 = empty, 22 = sync overflow item */
static volatile int mx_locked = 0;
static volatile int recv_waiters = 0;
static volatile int recv_sleeping = 0;
static volatile int recv_woken = 0;

static volatile int prod_committed = 0;
static volatile int prod_commit_ts = 0;
static volatile int overflow_set_ts = 0;
static volatile int lin_clock = 0;
static volatile int cons_got_eof = 0;
static volatile int cons_got_val = 0;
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

static void sc_fence(void) {
#ifndef MUTANT_DROP_DEKKER_FENCE
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
}

static int read_seq_acq(int idx) {
    int v = (idx == 0) ? seq0 : seq1;
    __CPROVER_fence("RRfence", "RWfence");
    return v;
}

static void write_seq_sc(int idx, int v) {
    sc_fence();
    if (idx == 0) seq0 = v; else seq1 = v;
    sc_fence();
}

static int ring_try_put(int val) {
#ifdef MUTANT_UNPACKED_CLOSE
    if (separate_closed) return -1;
#endif
#ifdef MUTANT_UNPACKED_OVERFLOW
    if (separate_overflow) return 0;
#endif
    int raw = tail_word;
    __CPROVER_fence("RRfence", "RWfence");
#ifndef MUTANT_UNPACKED_CLOSE
    if (raw & CLOSED_BIT) return -1;
#endif
#ifndef MUTANT_UNPACKED_OVERFLOW
    if (raw & OVERFLOW_BIT) return 0;
#endif
    int pos = raw >> 2;
    int idx = pos & 1;
    if (read_seq_acq(idx) != pos) return 0; /* full */

    /* Claim ticket atomically (hardened CAS requires exact raw: CLOSED=0 && OVERFLOW=0) */
    int ok = 0;
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    __CPROVER_atomic_begin();
    if (tail_word == raw) {
        tail_word = raw + POS_STEP;
        lin_clock = lin_clock + 1;
        prod_commit_ts = lin_clock;
        ok = 1;
    }
    __CPROVER_atomic_end();
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    if (!ok) return 0;

    /* Non-interruptible publish: write slot + publish seq */
    if (idx == 0) slot0 = val; else slot1 = val;
    write_seq_sc(idx, pos + 1);

    /* Dekker SeqCst check of recv_waiters */
    sc_fence();
    int w = recv_waiters;
    sc_fence();
    if (w > 0) {
        mx_lock();
        if (recv_sleeping) recv_woken = 1;
        mx_unlock();
    }
    return 1;
}

static int ring_try_get(void) {
    int pos = head_pos;
    __CPROVER_fence("RRfence", "RWfence");
    int idx = pos & 1;
    if (read_seq_acq(idx) != pos + 1) return 0;

    int ok = 0;
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    __CPROVER_atomic_begin();
    if (head_pos == pos) {
        head_pos = pos + 1;
        ok = 1;
    }
    __CPROVER_atomic_end();
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    if (!ok) return 0;

    int v = (idx == 0) ? slot0 : slot1;
    if (idx == 0) slot0 = 0; else slot1 = 0; /* immediate slot clear */
    write_seq_sc(idx, pos + CAP);
    return v;
}

static void *t1_producer(void *arg) {
    (void)arg;
    if (ring_try_put(11) == 1) {
        prod_committed = 1;
    }
    done_t1 = 1;
    return 0;
}

static void *t2_consumer(void *arg) {
    (void)arg;
    int v = ring_try_get();
    if (v != 0) {
        cons_got_val = v;
        done_t2 = 1;
        return 0;
    }
    /* Slow path: register recv_waiters under mx, SeqCst recheck ring/overflow/closed */
    mx_lock();
    sc_fence();
    __CPROVER_atomic_begin();
    recv_waiters = recv_waiters + 1;
    __CPROVER_atomic_end();
    sc_fence();

    v = ring_try_get();
    if (v != 0) {
        cons_got_val = v;
        sc_fence();
        __CPROVER_atomic_begin();
        recv_waiters = recv_waiters - 1;
        __CPROVER_atomic_end();
        sc_fence();
        mx_unlock();
        done_t2 = 1;
        return 0;
    }

    sc_fence();
    int raw = tail_word;
    int tpos = raw >> 2;
    int hpos = head_pos;
#ifdef MUTANT_UNPACKED_CLOSE
    int is_closed = separate_closed;
#else
    int is_closed = (raw & CLOSED_BIT) != 0;
#endif
    sc_fence();

    if (overflow_item != 0 && hpos == tpos) {
        cons_got_val = overflow_item;
        overflow_item = 0;
        __CPROVER_atomic_begin();
        recv_waiters = recv_waiters - 1;
        __CPROVER_atomic_end();
        mx_unlock();
        done_t2 = 1;
        return 0;
    }

    if (is_closed && hpos == tpos && overflow_item == 0) {
        cons_got_eof = 1;
        __CPROVER_atomic_begin();
        recv_waiters = recv_waiters - 1;
        __CPROVER_atomic_end();
        mx_unlock();
        done_t2 = 1;
        return 0;
    }

    recv_sleeping = 1;
    mx_unlock();
    done_t2 = 1;
    return 0;
}

static void *t3_adversary(void *arg) {
    (void)arg;
    int mode = nondet_int();
    if (mode == 0) {
        /* channel-close */
        mx_lock();
#ifdef MUTANT_UNPACKED_CLOSE
        separate_closed = 1;
#else
        __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
        __CPROVER_atomic_begin();
        tail_word = tail_word | CLOSED_BIT;
        __CPROVER_atomic_end();
        __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
        if (recv_sleeping) recv_woken = 1;
        mx_unlock();
    } else if (mode == 1) {
        /* channel-sync overflow push (item=22) */
        mx_lock();
#ifdef MUTANT_UNPACKED_OVERFLOW
        __CPROVER_atomic_begin();
        separate_overflow = 1;
        lin_clock = lin_clock + 1;
        overflow_set_ts = lin_clock;
        __CPROVER_atomic_end();
#else
        __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
        __CPROVER_atomic_begin();
        tail_word = tail_word | OVERFLOW_BIT;
        lin_clock = lin_clock + 1;
        overflow_set_ts = lin_clock;
        __CPROVER_atomic_end();
        __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
        overflow_item = 22;
        if (recv_sleeping) recv_woken = 1;
        mx_unlock();
    }
    done_t3 = 1;
    return 0;
}

int main(void) {
    __CPROVER_ASYNC_1: t1_producer(0);
    __CPROVER_ASYNC_2: t2_consumer(0);
    __CPROVER_ASYNC_3: t3_adversary(0);

    __CPROVER_assume(done_t1 == 1 && done_t2 == 1 && done_t3 == 1);

    /* Property 1: ZERO lost wakeups under PSO */
    int raw_end = tail_word;
    int any_event = prod_committed || (raw_end & CLOSED_BIT) || (overflow_item != 0);
#ifdef MUTANT_UNPACKED_CLOSE
    any_event = any_event || separate_closed;
#endif
    if (recv_sleeping && any_event) {
        assert(recv_woken == 1);
    }

    /* Property 2: ZERO lost item / premature EOF after close */
    if (cons_got_eof) {
        assert(prod_committed == 0);
    }

    /* Property 3 (Uniform Linearization Invariant): ZERO FIFO inversion under overflow */
    if (overflow_set_ts > 0 && prod_commit_ts > 0) {
        assert(prod_commit_ts < overflow_set_ts);
    }

    /* Property 4: ZERO GC retention on empty ring */
    if (head_pos == (raw_end >> 2)) {
        assert(slot0 == 0 && slot1 == 0);
    }

    return 0;
}
