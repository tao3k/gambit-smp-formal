/*
 * SPDX-FileCopyrightText: 2026 Guangtao / Gambit/Gerbil Contributors
 * SPDX-License-Identifier: MIT
 *
 * CBMC (--mm pso) Verification Harness:
 * Delimited Dynamic-Environment (Parameterization) Relativization, Rebasing,
 * and Space-Safe Delta Clearing on One-Shot Consumption.
 *
 * Negative Mutants (all 4 MUST fail verification):
 *   -DMUTANT_LEAK_CAPTURE_OUTER_DENV
 *   -DMUTANT_DROP_INNER_DENV_DELTA
 *   -DMUTANT_RETAIN_DENV_DELTA_ON_CONSUME
 *   -DMUTANT_MUTATE_SHARED_DENV_IN_PLACE
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

enum {
    V_INIT      = 0,
    V_CAP_OUTER = 1,
    V_CAP_INNER = 2,
    V_INV_EXT1  = 3,
    V_INV_EXT2  = 4
};

enum {
    STATE_LIVE     = 0,
    STATE_CONSUMED = 1,
    STATE_PROMOTED = 2
};

typedef struct {
    int p_outer;
    int p_inner;
} denv_t;

typedef struct {
    bool has_outer;
    int  outer_val;
    bool has_inner;
    int  inner_val;
} denv_delta_t;

static int g_state;
static int g_delta_retained;
static denv_delta_t g_delta;
static int g_t1_done;
static int g_t1_ok;

static void seq_fence(void) {
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static denv_delta_t relativize(denv_t prompt_env, denv_t cap_env) {
    denv_delta_t d;
#ifdef MUTANT_LEAK_CAPTURE_OUTER_DENV
    d.has_outer = true;
    d.outer_val = cap_env.p_outer;
#else
    d.has_outer = (cap_env.p_outer != prompt_env.p_outer);
    d.outer_val = cap_env.p_outer;
#endif
#ifdef MUTANT_DROP_INNER_DENV_DELTA
    d.has_inner = false;
    d.inner_val = V_INIT;
#else
    d.has_inner = (cap_env.p_inner != prompt_env.p_inner);
    d.inner_val = cap_env.p_inner;
#endif
    return d;
}

static denv_t rebase(denv_t call_env, const denv_delta_t *d) {
    denv_t out;
    out.p_outer = d->has_outer ? d->outer_val : call_env.p_outer;
    out.p_inner = d->has_inner ? d->inner_val : call_env.p_inner;
    return out;
}

static void async_promoted_replay(void) {
    denv_t call_env = { V_INV_EXT2, V_INIT };
    seq_fence();
#ifdef MUTANT_MUTATE_SHARED_DENV_IN_PLACE
    g_delta.has_outer = true;
    g_delta.outer_val = V_INV_EXT2;
#endif
    denv_t eff = rebase(call_env, &g_delta);
    int ok = (eff.p_outer == V_INV_EXT2) && (eff.p_inner == V_CAP_INNER);
    seq_fence();
    __CPROVER_atomic_begin();
    g_t1_ok = ok;
    g_t1_done = 1;
    __CPROVER_atomic_end();
}

static void test_oneshot_rebase_and_clear(void) {
    denv_t prompt_env = { V_CAP_OUTER, V_INIT };
    denv_t cap_env    = { V_CAP_OUTER, V_CAP_INNER };
    denv_t call_env   = { V_INV_EXT1,  V_INIT };

    g_state = STATE_LIVE;
    g_delta = relativize(prompt_env, cap_env);
    g_delta_retained = 1;
    seq_fence();

    /* Atomic LIVE -> CONSUMED */
    int prev;
    __CPROVER_atomic_begin();
    prev = g_state;
    if (prev == STATE_LIVE) {
        g_state = STATE_CONSUMED;
    }
    __CPROVER_atomic_end();
    assert(prev == STATE_LIVE);

    denv_delta_t local_d = g_delta;
#ifndef MUTANT_RETAIN_DENV_DELTA_ON_CONSUME
    g_delta_retained = 0;
#endif
    denv_t eff = rebase(call_env, &local_d);
    assert(eff.p_outer == V_INV_EXT1);
    assert(eff.p_outer != V_CAP_OUTER);
    assert(eff.p_inner == V_CAP_INNER);
    assert(g_state == STATE_CONSUMED);
    assert(g_delta_retained == 0);
}

static void test_promoted_concurrent_extents(void) {
    denv_t prompt_env = { V_CAP_OUTER, V_INIT };
    denv_t cap_env    = { V_CAP_OUTER, V_CAP_INNER };
    denv_t call_env1  = { V_INV_EXT1,  V_INIT };

    g_state = STATE_PROMOTED;
    g_delta = relativize(prompt_env, cap_env);
    g_delta_retained = 1;
    g_t1_done = 0;
    g_t1_ok = 0;
    seq_fence();

__CPROVER_ASYNC_1:
    async_promoted_replay();

    denv_t eff1 = rebase(call_env1, &g_delta);
    assert(eff1.p_outer == V_INV_EXT1);
    assert(eff1.p_inner == V_CAP_INNER);

    int done;
    __CPROVER_atomic_begin();
    done = g_t1_done;
    __CPROVER_atomic_end();
    __CPROVER_assume(done == 1);
    seq_fence();

    assert(g_t1_ok == 1);
    assert(g_delta_retained == 1);
}

int main(void) {
    test_oneshot_rebase_and_clear();
    test_promoted_concurrent_extents();
    return 0;
}
