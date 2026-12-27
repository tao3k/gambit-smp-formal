/*
 * File: "fiber_lf_broadcast_flocal_pctx_pso.c"
 * Bounded CBMC PSO verification harness for protocol (gambit/fiber):
 * 1. Lock-free per-slot seqlock multi-subscriber fiber-broadcast under PSO
 * (concurrent overwriting writer vs lock-free reader + close!).
 * 2. Inline fiber-local prompt-stop parity.
 * 3. Inline %tc-wipe-for-recycle-fast! zero-contamination check.
 *
 * Negative mutants (-DMUTANT=1..6) each inject one targeted bug and MUST fail (rc=10):
 * MUTANT=1: Writer omits odd seq[idx] = (t<<1)|1 pre-write marker (torn read)
 * MUTANT=2: Reader omits post-read sq2 == expect validation (overwritten payload)
 * MUTANT=3: Writer omits release fence between buf[idx] store and even seq commit (PSO WW reorder)
 * MUTANT=4: Reader returns EOF on closed==1 even when nxt < tail (drops unread item)
 * MUTANT=5: Inline fiber-local ignores active default prompt frame (prompt boundary leak)
 * MUTANT=6: Inline %tc-wipe-for-recycle-fast! recycles tc with non-empty mc (frame leak)
 * MUTANT=7: Broadcast Dekker fiber parker omits seq_cst fence (PSO lost wakeup)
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
 * 1. Lock-Free Per-Slot Seqlock Multi-Subscriber Broadcast under PSO
 * cap = 1, ring_cap = 1 (mask = 0) to maximize slot-overwrite contention!
 * ============================================================================ */
static volatile int bc_state;   /* (tail << 1) | closed */
static volatile int bc_seq0;    /* 0, (t<<1)|1 (writing), (t+1)<<1 (ready) */
static volatile int bc_buf0;    /* payload = message seq t */

static void bc_writer_send_one(int t) {
#if MUTANT != 1
    bc_seq0 = (t << 1) | 1; /* relaxed odd seq before release payload store */
    fence_rel();
#endif
    bc_buf0 = t;
#if MUTANT != 3
    fence_rel();
#endif
    bc_seq0 = (t + 1) << 1;
#if MUTANT != 3
    fence_seq_cst();
#endif
    bc_state = (t + 1) << 1;
    fence_seq_cst();
}

static void bc_writer_thread(void) {
    /* Overwrites slot 0 with message 1 (t=1) right after message 0 (t=0) */
    bc_writer_send_one(1);
}

static void test_broadcast_seqlock_pso(void) {
    /* Start with message 0 already committed in slot 0 */
    bc_buf0 = 0;
    bc_seq0 = 2;    /* (0 + 1) << 1 */
    bc_state = 2;   /* (1 << 1) | 0 */

    int got_valid = 0;
    int read_nxt = -1;
    int read_val = -1;

__CPROVER_ASYNC_1:
    bc_writer_thread();

    /* Lock-free reader attempts to read message 0 (nxt=0) concurrently with writer sending 1 */
    int s = bc_state;
    fence_acq();
    int t = s >> 1;
    int oldest = (t > 1) ? (t - 1) : 0;
    int nxt = 0;
    if (nxt < oldest) nxt = oldest;
    if (nxt < t) {
        int expect = (nxt + 1) << 1;
        int sq1 = bc_seq0;
        fence_acq();
        if (sq1 == expect) {
            int v = bc_buf0;
            fence_acq();
            int sq2 = bc_seq0;
#if MUTANT == 2
            got_valid = 1;
            read_nxt = nxt;
            read_val = v;
#else
            if (sq2 == expect) {
                got_valid = 1;
                read_nxt = nxt;
                read_val = v;
            }
#endif
        }
    }

    if (got_valid) {
        /* If lock-free read succeeded, payload MUST equal the exact sequence read! */
        assert(read_val == read_nxt);
    }
}

static void test_broadcast_closed_drain(void) {
    /* Channel has 1 unread item (tail=1) and is closed (state = (1<<1)|1 = 3).
     * Reader at nxt=0 MUST receive message 0, NOT premature EOF! */
    int state = (1 << 1) | 1;
    int tail = state >> 1;
    int closed = state & 1;
    int nxt = 0;
    int got_eof = 0;
#if MUTANT == 4
    if (closed) got_eof = 1;
#else
    if (nxt >= tail && closed) got_eof = 1;
#endif
    assert(got_eof == 0);
}

/* ============================================================================
 * 2. Inline fiber-local Prompt-Stop Parity
 * ============================================================================ */
static void test_flocal_prompt_stop(void) {
    int has_default_prompt = 1;
    int outer_env = 10;
    int inner_env = 0; /* empty inside prompt */
    int res;
#if MUTANT == 5
    /* Bug: skips prompt check and leaks outer mark across default prompt */
    res = (inner_env != 0) ? inner_env : outer_env;
#else
    if (!has_default_prompt) {
        res = (inner_env != 0) ? inner_env : outer_env;
    } else {
        res = inner_env;
    }
#endif
    assert(res == 0);
}

/* ============================================================================
 * 3. Inline %tc-wipe-for-recycle-fast! Zero-Contamination Guard
 * ============================================================================ */
static void test_tc_recycle_guard(void) {
    int mc_nonempty = 1;
    int barriers_nonempty = 0;
    int recycled = 0;
#if MUTANT == 6
    recycled = 1;
#else
    if (!mc_nonempty && !barriers_nonempty) {
        recycled = 1;
    }
#endif
    assert(recycled == 0);
}

/* ============================================================================
 * 4. Broadcast Lock-Free Fiber Waiter Dekker Protocol under PSO
 * Producer: W_seq(state) -> fence_seq_cst -> R(sel_cnt)
 * Waiter: W_seq(sel_cnt) -> fence_seq_cst -> R(state)
 * Invariant: never both (producer sees sel_cnt==0 && waiter sees old state)
 * ============================================================================ */
static volatile int dk_state;
static volatile int dk_sel_cnt;
static volatile int dk_prod_saw_waiter;
static volatile int dk_prod_done;
static volatile int dk_waiter_parked;

static void dk_producer_thread(void) {
    dk_state = 2; /* tail = 1 */
#if MUTANT != 7
    fence_seq_cst();
#endif
    dk_prod_saw_waiter = (dk_sel_cnt > 0);
    fence_rel();
    dk_prod_done = 1;
}

static void test_broadcast_dekker_park_pso(void) {
    dk_state = 0;
    dk_sel_cnt = 0;
    dk_prod_saw_waiter = 0;
    dk_prod_done = 0;
    dk_waiter_parked = 0;

__CPROVER_ASYNC_2:
    dk_producer_thread();

    /* Subscriber parking under sel-lock */
    dk_sel_cnt = 1;
#if MUTANT != 7
    fence_seq_cst();
#endif
    int s = dk_state;
    if ((s >> 1) == 0) {
        dk_waiter_parked = 1;
    }

    if (dk_prod_done) {
        fence_acq();
        assert(!(dk_waiter_parked && !dk_prod_saw_waiter));
    }
}

int main(void) {
    test_broadcast_seqlock_pso();
    test_broadcast_closed_drain();
    test_flocal_prompt_stop();
    test_tc_recycle_guard();
    test_broadcast_dekker_park_pso();
    return 0;
}
