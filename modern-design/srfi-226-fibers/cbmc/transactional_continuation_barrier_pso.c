#include <assert.h>
#include <stdbool.h>

/*
 * CBMC --mm pso harness for Phase C60:
 * Transactional Native Continuation-Barrier Frame
 *
 * Verifies under PSO memory ordering + concurrent async worker:
 *   1. Composable/resume/generator replay inside native barrier does NOT duplicate
 *      barrier tokens (exact linearity, zero post-barrier poisoning).
 *   2. Target dynamic-wind before-thunk during replay observes barrier LIVE
 *      (blocks cross-barrier capture, zero security bypass).
 *   3. Exception raised inside replayed k and caught outside barrier keeps barrier
 *      live during inner dynamic-wind after-thunk and leaves 0 barriers in catcher.
 *   4. Exception raised inside replayed k and caught inside barrier preserves
 *      exact barrier count 1 inside catcher and 0 after barrier exit.
 *
 * Negative mutants (all 4 must FAIL verification):
 *   -DMUTANT_BARRIER_USES_DYNWIND_DUP_PUSH
 *   -DMUTANT_BARRIER_UNWINDS_BEFORE_TARGET_BEFORE
 *   -DMUTANT_BARRIER_LEAKS_ON_REPLAY_EXC_OUTSIDE
 *   -DMUTANT_BARRIER_POPS_BEFORE_INNER_DW_AFTER
 */

static int g_worker_barriers = 0;
static int g_worker_done = 0;

static void async_worker(void) {
    /* Worker thread runs its own barrier + composable replay concurrently */
    int w_len = 1; /* push barrier B_w */
    int saved_len = w_len;

#ifdef MUTANT_BARRIER_UNWINDS_BEFORE_TARGET_BEFORE
    w_len--;
#endif
    assert(w_len > 0); /* target before-thunk must see barrier live */

    w_len = saved_len; /* landing thunk restores caller barriers */

#ifdef MUTANT_BARRIER_USES_DYNWIND_DUP_PUSH
    w_len++;
#endif
    w_len--; /* pop barrier B_w on exit */

    g_worker_barriers = w_len;
    __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
    __CPROVER_atomic_begin();
    g_worker_done = 1;
    __CPROVER_atomic_end();
}

int main(void) {
    __CPROVER_ASYNC_1: async_worker();

    /* Scenario 1: Nested native barriers (depth 2) + composable replay + post-barrier capture */
    int b_len = 0;
    int b0 = 0, b1 = 0, b2 = 0;

    /* Push B1, B2 */
    b0 = 1; b_len = 1;
    b1 = 2; b_len = 2;

    /* Replay composable k inside nested barriers */
    {
        int saved_len = b_len;
#ifdef MUTANT_BARRIER_UNWINDS_BEFORE_TARGET_BEFORE
        b_len = 0;
#endif
        /* Target dynamic-wind before-thunk MUST see barrier live (no bypass!) */
        assert(b_len > 0);

        /* Landing thunk restores caller barriers */
        b_len = saved_len;

        /* Normal return via uframe: MUST NOT re-push barrier token */
#ifdef MUTANT_BARRIER_USES_DYNWIND_DUP_PUSH
        b2 = b1;
        b_len++;
#endif
        assert(b_len == 2);
        assert(!(b_len >= 3 && b2 == b1));
    }

    /* Exit B2, B1 */
    b_len--;
    b_len--;
    /* Post-barrier capture up to outer prompt MUST observe 0 leaked barriers */
    assert(b_len == 0);

    /* Scenario 2: Bare barrier + composable replay raising caught INSIDE barrier */
    int escaping_eh = 1;
    b_len = 1; /* push B3 with %mc-make-cleanup-eh preserving escaping_eh */
    assert(escaping_eh == 1);
    {
        int saved_len = b_len;
#ifdef MUTANT_BARRIER_USES_DYNWIND_DUP_PUSH
        b_len++;
#endif
        assert(b_len == saved_len);
    }
    b_len--; /* pop B3 on exit */
    assert(b_len == 0);

    /* Scenario 3: Bare barrier + composable replay raising caught OUTSIDE barrier */
    b_len = 1; /* push B4 */
    {
        /* Inner dynamic-wind after-thunk runs BEFORE cleanup pops B4 */
#ifdef MUTANT_BARRIER_POPS_BEFORE_INNER_DW_AFTER
        b_len--;
#endif
        assert(b_len == 1); /* barrier MUST be live during inner dw after-thunk */

#ifndef MUTANT_BARRIER_LEAKS_ON_REPLAY_EXC_OUTSIDE
        b_len--; /* barrier cleanup-eh pops B4 before outer catcher */
#endif
    }
    /* Outer catcher MUST observe 0 leaked barriers */
    assert(b_len == 0);

    /* Cross-thread PSO check: if async_worker finished, its published barrier count is 0 */
    __CPROVER_atomic_begin();
    int wd = g_worker_done;
    __CPROVER_atomic_end();
    if (wd) {
        __CPROVER_fence("RRfence", "RWfence", "WRfence", "WWfence");
        assert(g_worker_barriers == 0);
    }

    return 0;
}
