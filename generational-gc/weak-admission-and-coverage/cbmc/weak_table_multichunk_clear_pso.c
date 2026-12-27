/*
 * CBMC (--mm pso) Weak-Memory Verification Harness:
 *   Multi-Chunk Weak Hash-Table Clear, SATB Revival Barrier & Immix Sweep Ordering
 *
 * Domain: generational-gc/weak-admission-and-coverage
 * Target symbols: ___GCHASHTABLE_FLAGS, weak-table remark clearing & Immix sweep gate.
 *
 * Negative Mutants (4/4 must FAIL under cbmc --mm pso):
 *   -DMUTANT_WEAK_READER_MISSES_SATB_SHADE : mutator revives weak key without SATB shade
 *   -DMUTANT_WEAK_SKIP_SECOND_CHUNK        : remark clears only chunk 0 and misses chunk 1
 *   -DMUTANT_WEAK_SWEEP_BEFORE_CLEAR       : sweep runs before remark finishes clearing
 *   -DMUTANT_WEAK_RELAXED_CLEAR_PUBLISH    : remark publishes clear_epoch relaxed (PSO reorder)
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

#define NUM_CHUNKS 2
#define OBJ_NONE   0
#define OBJ_WEAK0  1
#define OBJ_WEAK1  2

static inline void pso_store_release(volatile int *p, int v) {
    __CPROVER_fence("WWfence", "RWfence");
    *p = v;
}

static inline int pso_load_acquire(volatile int *p) {
    int v = *p;
    __CPROVER_fence("RRfence", "RWfence");
    return v;
}

static volatile int obj_marked[3] = {0, 0, 0};
static volatile int obj_swept[3]  = {0, 0, 0};
static volatile int chunk_key[NUM_CHUNKS] = {OBJ_WEAK0, OBJ_WEAK1};
static volatile int chunk_val[NUM_CHUNKS] = {42, 99};

static volatile int satb_active = 1;
static volatile int remark_started = 0;
static volatile int clear_epoch = 0;
static volatile int mutator_held_key = OBJ_NONE;
static volatile int mutator_done = 0;
static volatile int collector_done = 0;
static volatile int sweeper_done = 0;

static void mutator_step(void) {
    if (nondet_int()) {
        int k = pso_load_acquire(&chunk_key[0]);
        if (k != OBJ_NONE && pso_load_acquire(&remark_started) == 0) {
#ifndef MUTANT_WEAK_READER_MISSES_SATB_SHADE
            if (pso_load_acquire(&satb_active) != 0) {
                pso_store_release(&obj_marked[k], 1);
            }
#endif
            pso_store_release(&mutator_held_key, k);
        }
    }
    pso_store_release(&mutator_done, 1);
}

static void collector_step(void) {
    /* Quiescent remark cut waits for mutator safe-point */
    __CPROVER_assume(pso_load_acquire(&mutator_done) == 1);
    remark_started = 1;
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

    int held = pso_load_acquire(&mutator_held_key);
    if (held != OBJ_NONE) {
        assert(pso_load_acquire(&obj_marked[held]) == 1);
    }

#ifdef MUTANT_WEAK_SKIP_SECOND_CHUNK
    int limit = 1;
#else
    int limit = NUM_CHUNKS;
#endif
    for (int c = 0; c < limit; c++) {
        int k = chunk_key[c];
        if (k != OBJ_NONE && pso_load_acquire(&obj_marked[k]) == 0) {
            chunk_key[c] = OBJ_NONE;
            chunk_val[c] = 0;
        }
    }

#ifdef MUTANT_WEAK_RELAXED_CLEAR_PUBLISH
    clear_epoch = 1;
#else
    pso_store_release(&clear_epoch, 1);
#endif
    pso_store_release(&collector_done, 1);
}

static void sweeper_step(void) {
#ifndef MUTANT_WEAK_SWEEP_BEFORE_CLEAR
    if (pso_load_acquire(&clear_epoch) == 0) {
        pso_store_release(&sweeper_done, 1);
        return;
    }
#endif
    for (int id = 1; id <= 2; id++) {
        if (pso_load_acquire(&obj_marked[id]) == 0) {
            obj_swept[id] = 1;
            for (int c = 0; c < NUM_CHUNKS; c++) {
                int k = chunk_key[c];
                assert(k != id);
            }
        }
    }
    pso_store_release(&sweeper_done, 1);
}

int main(void) {
    __CPROVER_ASYNC_1:
    {
        mutator_step();
    }
    __CPROVER_ASYNC_2:
    {
        collector_step();
    }
    sweeper_step();

    __CPROVER_assume(pso_load_acquire(&mutator_done) == 1);
    __CPROVER_assume(pso_load_acquire(&collector_done) == 1);
    __CPROVER_assume(pso_load_acquire(&sweeper_done) == 1);

    int held = pso_load_acquire(&mutator_held_key);
    if (held != OBJ_NONE) {
        assert(obj_swept[held] == 0);
        assert(chunk_key[0] == held);
    }
    assert(chunk_key[1] == OBJ_NONE);
    return 0;
}
