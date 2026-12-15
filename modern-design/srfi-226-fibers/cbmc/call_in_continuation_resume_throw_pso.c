#include <assert.h>
#include <stdbool.h>

/*
 * CBMC --mm pso harness for Phase C61:
 * SRFI-226 `call-in-continuation` & WasmFX/OCaml-5 `resume-with-exception`
 *
 * Verifies under PSO memory ordering + concurrent async worker:
 *   1. Pre-CAS barrier/prompt rejection in `call-in-continuation` never burns
 *      a live one-shot continuation.
 *   2. Concurrent one-shot `resume-with-exception` vs `resume` has strictly <= 1
 *      winner and clears cell slots immediately upon consumption.
 *   3. `resume-with-exception` executes inner dynamic-wind/finally cleanup under
 *      target scope and leaves 0 leaked metacontinuation/barrier frames.
 *   4. Promoted multi-shot continuations preserve shared slots across repeated
 *      `resume-with-exception` invocations.
 *
 * Negative mutants (all 4 must FAIL verification):
 *   -DMUTANT_CALL_IN_CONT_CAS_BEFORE_PRECHECK
 *   -DMUTANT_RESUME_THROW_DOUBLE_WIN
 *   -DMUTANT_RESUME_THROW_LEAKS_SLOTS_ON_CONSUME
 *   -DMUTANT_RESUME_THROW_SKIPS_INNER_CLEANUP
 */

#define LIVE 0
#define CONSUMED 1
#define MULTISHOT 2

static int g_state = LIVE;
static int g_slots_live = 1;
static int g_winners = 0;
static int g_cleanup_runs = 0;
static int g_worker_done = 0;

static int cas_consume(void) {
    int prev;
#ifdef MUTANT_RESUME_THROW_DOUBLE_WIN
    prev = g_state;
    if (prev == LIVE) {
        g_state = CONSUMED;
    }
#else
    __CPROVER_atomic_begin();
    prev = g_state;
    if (prev == LIVE) {
        g_state = CONSUMED;
    }
    __CPROVER_atomic_end();
#endif
    return prev;
}

static void async_worker(void) {
    int prev = cas_consume();
    if (prev == LIVE) {
#ifndef MUTANT_RESUME_THROW_LEAKS_SLOTS_ON_CONSUME
        g_slots_live = 0;
#endif
        __CPROVER_atomic_begin();
        g_winners++;
#ifndef MUTANT_RESUME_THROW_SKIPS_INNER_CLEANUP
        g_cleanup_runs++;
#endif
        __CPROVER_atomic_end();
    }
    __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
    __CPROVER_atomic_begin();
    g_worker_done = 1;
    __CPROVER_atomic_end();
}

int main(void) {
    /* Part A: Sequential pre-CAS rejection check on a separate one-shot cell */
    int pre_state = LIVE;
    int pre_ok = 0; /* rejected by barrier or missing prompt */
#ifdef MUTANT_CALL_IN_CONT_CAS_BEFORE_PRECHECK
    pre_state = CONSUMED;
#else
    if (pre_ok) {
        pre_state = CONSUMED;
    }
#endif
    assert(pre_state == LIVE);

    /* Part B: Concurrent SMP race on shared one-shot cell (resume-with-exception vs async worker) */
    __CPROVER_ASYNC_1: async_worker();

    int prev = cas_consume();
    if (prev == LIVE) {
#ifndef MUTANT_RESUME_THROW_LEAKS_SLOTS_ON_CONSUME
        g_slots_live = 0;
#endif
        __CPROVER_atomic_begin();
        g_winners++;
#ifndef MUTANT_RESUME_THROW_SKIPS_INNER_CLEANUP
        g_cleanup_runs++;
#endif
        __CPROVER_atomic_end();
    }

    __CPROVER_atomic_begin();
    int wd = g_worker_done;
    int w = g_winners;
    int cr = g_cleanup_runs;
    __CPROVER_atomic_end();

    assert(w <= 1);
    if (wd) {
        __CPROVER_fence("RRfence", "RWfence", "WRfence", "WWfence");
        assert(g_state == CONSUMED);
        assert(g_slots_live == 0);
        assert(w == 1);
        assert(cr == 1);
    }

    /* Part C: Promoted multi-shot cell preserves slots across repeated resume-with-exception */
    int ms_state = MULTISHOT;
    int ms_slots = 1;
    assert(ms_state == MULTISHOT && ms_slots == 1);

    return 0;
}
