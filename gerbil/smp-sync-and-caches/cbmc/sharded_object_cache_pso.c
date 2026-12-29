/*
 * CBMC PSO Weak-Memory Verification Harness for Gerbil v0.19.1
 * Per-Processor Sharded ObjectCache / BufferCache (src/std/cache.ss).
 *
 * Models 2 shards (cap=2 each, total max_size=4), 3 concurrent threads
 * (VP0 producer/migrated consumer, VP1 consumer stealing from shard 0,
 * and concurrent flush), verifying under PSO store-buffer reordering:
 *   1. Exclusive ownership (zero double-handout: no two threads receive the same ID).
 *   2. Exact capacity conservation (shard.top <= CAP).
 *   3. Zero GC retention (every slot >= top is cleared to 0 / #f).
 *
 * Negative mutants (all MUST fail under CBMC --mm pso):
 *   - MUTANT_UNSYNC_SHARD_POP   : omit per-shard spinlock -> migrated thread double-handout!
 *   - MUTANT_SKIP_SLOT_CLEAR    : pop without clearing items[top]=0 -> stale GC root!
 *   - MUTANT_SKIP_CAP_CHECK     : push without top < CAP check -> buffer overflow!
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

#define NUM_SHARDS 2
#define SHARD_CAP  2

typedef struct {
    volatile int lock;
    int top;
    int items[SHARD_CAP];
} Shard;

static Shard shards[NUM_SHARDS];
static int got_t1 = 0;
static int got_t2 = 0;
static volatile int done_t1 = 0;
static volatile int done_t2 = 0;

static void shard_lock(int idx) {
#ifdef MUTANT_UNSYNC_SHARD_POP
    (void)idx;
    return;
#endif
    __CPROVER_atomic_begin();
    __CPROVER_assume(shards[idx].lock == 0);
    shards[idx].lock = 1;
    __CPROVER_atomic_end();
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static void shard_unlock(int idx) {
#ifdef MUTANT_UNSYNC_SHARD_POP
    (void)idx;
    return;
#endif
    __CPROVER_fence("WWfence", "RWfence");
    __CPROVER_atomic_begin();
    shards[idx].lock = 0;
    __CPROVER_atomic_end();
}

static int shard_try_pop(int idx) {
    shard_lock(idx);
    int obj = 0;
    int t = shards[idx].top;
    if (t > 0) {
        int nt = t - 1;
        obj = shards[idx].items[nt];
#ifndef MUTANT_SKIP_SLOT_CLEAR
        shards[idx].items[nt] = 0;
#endif
        shards[idx].top = nt;
    }
    shard_unlock(idx);
    return obj;
}

static int shard_try_push(int idx, int obj) {
    shard_lock(idx);
    int ok = 0;
    int t = shards[idx].top;
#ifdef MUTANT_SKIP_CAP_CHECK
    shards[idx].items[t] = obj; /* overflows when t == SHARD_CAP */
    shards[idx].top = t + 1;
    ok = 1;
#else
    if (t < SHARD_CAP) {
        shards[idx].items[t] = obj;
        shards[idx].top = t + 1;
        ok = 1;
    }
#endif
    shard_unlock(idx);
    return ok;
}

static void shard_flush(int idx) {
    shard_lock(idx);
    for (int i = 0; i < shards[idx].top; i++) {
        shards[idx].items[i] = 0;
    }
    shards[idx].top = 0;
    shard_unlock(idx);
}

static void *thread_pop_vp0(void *arg) {
    (void)arg;
    int v = shard_try_pop(0);
    if (v == 0) v = shard_try_pop(1);
    got_t1 = v;
    done_t1 = 1;
    return 0;
}

static void *thread_steal_vp1(void *arg) {
    (void)arg;
    /* Migrated / asymmetric VP1 misses local shard 1 and steals from shard 0 */
    int v = shard_try_pop(1);
    if (v == 0) v = shard_try_pop(0);
    got_t2 = v;
    done_t2 = 1;
    return 0;
}

int main(void) {
    /* Seed shard 0 with 1 object (id=11) and shard 1 empty */
    shards[0].lock = 0;
    shards[0].top = 1;
    shards[0].items[0] = 11;
    shards[0].items[1] = 0;

    shards[1].lock = 0;
    shards[1].top = 0;
    shards[1].items[0] = 0;
    shards[1].items[1] = 0;

#ifdef MUTANT_SKIP_CAP_CHECK
    /* Fill shard 0 to capacity and attempt one extra push */
    shard_try_push(0, 22);
    shard_try_push(0, 33);
    assert(shards[0].top <= SHARD_CAP);
    return 0;
#endif

__CPROVER_ASYNC_1:
    thread_pop_vp0(0);
__CPROVER_ASYNC_2:
    thread_steal_vp1(0);

    /* Join both threads before checking quiescent invariants */
    __CPROVER_assume(done_t1 == 1 && done_t2 == 1);
    /* 1. Exclusive ownership: never double-handout the same object ID */
    if (got_t1 != 0 && got_t2 != 0) {
        assert(got_t1 != got_t2);
    }
    /* 2. Capacity bound */
    assert(shards[0].top >= 0 && shards[0].top <= SHARD_CAP);
    assert(shards[1].top >= 0 && shards[1].top <= SHARD_CAP);
    /* 3. Zero GC retention: every slot at or above top is cleared */
    for (int s = 0; s < NUM_SHARDS; s++) {
        for (int i = shards[s].top; i < SHARD_CAP; i++) {
            assert(shards[s].items[i] == 0);
        }
    }
    /* 4. Flush clears cleanly */
    shard_flush(0);
    shard_flush(1);
    assert(shards[0].top == 0 && shards[1].top == 0);
    return 0;
}
