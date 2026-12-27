/*
 * CBMC (--mm pso) Weak-Memory Verification Harness:
 *   Cross-Processor Will Reachability Cut, Single-Firing Claim & Executable-Will Drain
 *
 * Domain: generational-gc/will-cut-and-drain
 * Target symbols: ##gc-pop-executable-will!, ##will-claim-action!, ##final-will-registry-take-all!
 *
 * Negative Mutants (4/4 must FAIL under cbmc --mm pso):
 *   -DMUTANT_WILL_DOUBLE_ENQUEUE           : non-atomic claim allows both workers to fire will
 *   -DMUTANT_WILL_SKIP_TESTATOR_SHADE      : remark enqueues will without shading testator
 *   -DMUTANT_WILL_DRAIN_BEFORE_REMARK_CUT  : worker drains will before remark cut finishes
 *   -DMUTANT_WILL_DROP_PUBLISH_RELEASE     : remark publishes exec_ready relaxed (PSO reorder)
 */

#include <assert.h>
#include <stdint.h>

#define ACTION_LIVE 777
#define ACTION_NONE 0

static inline void pso_store_release(volatile int *p, int v) {
    __CPROVER_fence("WWfence", "RWfence");
    *p = v;
}

static inline int pso_load_acquire(volatile int *p) {
    int v = *p;
    __CPROVER_fence("RRfence", "RWfence");
    return v;
}

static volatile int testator_marked = 0;
static volatile int action_marked = 0;
static volatile int testator_swept = 0;
static volatile int will_testator_val = 0;
static volatile int will_action_slot = ACTION_LIVE;

static volatile int remark_cut_done = 0;
static volatile int exec_queue_ready = 0;
static volatile int action_runs = 0;

static volatile int col_done = 0;
static volatile int w1_done = 0;
static volatile int w2_done = 0;

static void collector_cut_step(void) {
    if (testator_marked == 0) {
#ifndef MUTANT_WILL_SKIP_TESTATOR_SHADE
        testator_marked = 1;
#endif
        action_marked = 1;
        will_testator_val = 1234;
        will_action_slot = ACTION_LIVE;
        remark_cut_done = 1;
#ifdef MUTANT_WILL_DROP_PUBLISH_RELEASE
        exec_queue_ready = 1;
#else
        pso_store_release(&exec_queue_ready, 1);
#endif
    }
    if (testator_marked == 0) {
        testator_swept = 1;
    }
    pso_store_release(&col_done, 1);
}

static void drain_worker_step(volatile int *done_flag) {
#ifndef MUTANT_WILL_DRAIN_BEFORE_REMARK_CUT
    if (pso_load_acquire(&exec_queue_ready) == 0) {
        pso_store_release(done_flag, 1);
        return;
    }
#endif

    int act = ACTION_NONE;
#ifdef MUTANT_WILL_DOUBLE_ENQUEUE
    act = will_action_slot;
    if (act != ACTION_NONE) {
        will_action_slot = ACTION_NONE;
    }
#else
    __CPROVER_atomic_begin();
    act = will_action_slot;
    if (act != ACTION_NONE) {
        will_action_slot = ACTION_NONE;
    }
    __CPROVER_atomic_end();
#endif

    if (act != ACTION_NONE) {
        assert(remark_cut_done == 1);
        assert(will_testator_val == 1234);
        assert(testator_marked == 1);
        assert(action_marked == 1);
        assert(testator_swept == 0);
        __CPROVER_atomic_begin();
        action_runs = action_runs + 1;
        __CPROVER_atomic_end();
    }
    pso_store_release(done_flag, 1);
}

int main(void) {
    __CPROVER_ASYNC_1:
    {
        collector_cut_step();
    }
    __CPROVER_ASYNC_2:
    {
        drain_worker_step(&w1_done);
    }
    drain_worker_step(&w2_done);

    __CPROVER_assume(pso_load_acquire(&col_done) == 1);
    __CPROVER_assume(pso_load_acquire(&w1_done) == 1);
    __CPROVER_assume(pso_load_acquire(&w2_done) == 1);

    assert(action_runs <= 1);
    if (action_runs == 1) {
        assert(testator_swept == 0);
    }
    return 0;
}
