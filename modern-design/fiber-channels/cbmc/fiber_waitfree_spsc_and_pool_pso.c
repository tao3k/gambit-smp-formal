/*
 * Stage M27 (Phase C80) CBMC --mm pso Verification Harness
 * Scalar-global PSO model (zero pointers/arrays in concurrent paths).
 *
 * Verifies:
 *   S1: Wait-free fetch_add(head, +2) on SPSC consumer pop concurrent with
 *       producer CAS(head, rh, rh | 1) preserves tx_wait bit and never loses
 *       a wakeup under PSO.
 *   S2: Deferred spawn-wake coalescing + mandatory flush-wake before spawner
 *       park never strands an item when worker sleeps under PSO.
 *   S3: Structured fiber-pool close/submit/drain race: closed pool rejects
 *       new submissions and drains every accepted job before close returns.
 *
 * Negative mutants (all 4 must fail CBMC):
 *   -DMUTANT_LDADD_CORRUPTS_WAIT_BIT
 *   -DMUTANT_SPAWN_NO_FLUSH_WAKE
 *   -DMUTANT_POOL_ACCEPT_AFTER_CLOSE
 *   -DMUTANT_POOL_SKIP_DRAIN
 */

#include <assert.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

static inline void fence_seq(void) { __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence"); }
static inline void fence_rel(void) { __CPROVER_fence("WWfence", "RWfence"); }
static inline void fence_acq(void) { __CPROVER_fence("RRfence", "RWfence"); }

/* --- S1: Wait-free LDADDL SPSC pop vs producer tx_wait CAS --- */
/* Ring cap = 1, initially full: tail = 1, head = (0 << 1) | 0 = 0 */
static int s1_tail = 1;
static int s1_head = 0;
static int s1_txf = 0;
static int s1_prod_parked = 0;
static int s1_cons_woke = 0;

static void s1_producer(void) {
    /* Ring looks full (tail - (head >> 1) == 1); publish txf then set tx_wait bit */
    s1_txf = 1;
    fence_seq();
    int ok = 0;
    __CPROVER_atomic_begin();
    int rh = s1_head;
    if ((s1_tail - (rh >> 1)) >= 1) {
        s1_head = rh | 1;
        ok = 1;
    }
    __CPROVER_atomic_end();
    fence_seq();
    /* Dekker re-check after setting bit 0 */
    int rh2 = s1_head;
    if (ok && (s1_tail - (rh2 >> 1)) >= 1) {
        s1_prod_parked = 1;
    } else {
        /* Cancel park */
        __CPROVER_atomic_begin();
        if (s1_txf == 1) {
            s1_txf = 0;
        }
        __CPROVER_atomic_end();
    }
}

static void s1_consumer(void) {
    /* Wait-free fetch_add(head, +2) advancing pos 0 -> 1 while preserving bit 0 */
    fence_rel();
    int old_h;
    int new_h;
    __CPROVER_atomic_begin();
    old_h = s1_head;
#ifdef MUTANT_LDADD_CORRUPTS_WAIT_BIT
    new_h = ((old_h >> 1) + 1) << 1; /* BUG: overwrites bit 0 with 0! */
#else
    new_h = old_h + 2;               /* LDADDL +2 preserves bit 0 atomically */
#endif
    s1_head = new_h;
    __CPROVER_atomic_end();
    fence_seq();
    if (new_h & 1) {
        __CPROVER_atomic_begin();
        if (s1_txf == 1) {
            s1_txf = 0;
            s1_cons_woke = 1;
        }
        __CPROVER_atomic_end();
    }
}

/* --- S2: Deferred spawn-wake coalescing + flush-wake before park --- */
static int s2_dq = 0;
static int s2_waiters = 0;
static int s2_woke = 0;
static int s2_worker_slept = 0;

static void s2_spawner(void) {
    /* Push item 1 (co-alesced / skipped direct wake) */
    s2_dq = 1;
    fence_rel();
    /* Spawner finishes burst and parks: mandatory flush-wake with seq_cst */
#ifndef MUTANT_SPAWN_NO_FLUSH_WAKE
    fence_seq();
    if (s2_dq > 0 && s2_waiters > 0) {
        s2_woke = 1;
    }
#endif
}

static void s2_worker(void) {
    s2_waiters = 1;
    fence_seq();
    if (s2_dq == 0) {
        s2_worker_slept = 1;
    }
}

/* --- S3: Structured fiber-pool close/submit/drain --- */
static int s3_closed = 0;
static int s3_accepted = 0;
static int s3_done = 0;
static int s3_close_returned = 0;

static void s3_submitter(void) {
    __CPROVER_atomic_begin();
#ifdef MUTANT_POOL_ACCEPT_AFTER_CLOSE
    s3_accepted += 1; /* BUG: accepts job even after close! */
#else
    if (!s3_closed) {
        s3_accepted += 1;
    }
#endif
    __CPROVER_atomic_end();
}

static void s3_closer_and_worker(void) {
    __CPROVER_atomic_begin();
    s3_closed = 1;
    __CPROVER_atomic_end();
    fence_seq();
#ifndef MUTANT_POOL_SKIP_DRAIN
    /* Drain all accepted jobs before close returns */
    __CPROVER_atomic_begin();
    s3_done = s3_accepted;
    __CPROVER_atomic_end();
#endif
    s3_close_returned = 1;
}

int main(void) {
    /* Scenario 1 */
    __CPROVER_ASYNC_1: s1_producer();
    s1_consumer();
    /* Head pos advanced to 1, and producer is NEVER stranded parked without wakeup */
    assert((s1_head >> 1) == 1);
    assert(!(s1_prod_parked == 1 && s1_txf == 1 && s1_cons_woke == 0));

    /* Scenario 2 */
    __CPROVER_ASYNC_2: s2_worker();
    s2_spawner();
    /* Never stranded: if worker slept with dq == 1, spawner flush woke it */
    assert(!(s2_worker_slept == 1 && s2_dq > 0 && s2_woke == 0));

    /* Scenario 3 */
    __CPROVER_ASYNC_3: s3_submitter();
    s3_closer_and_worker();
    assert(s3_close_returned == 1);
    assert(s3_done == s3_accepted);

    return 0;
}
