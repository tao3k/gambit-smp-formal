/*
 * CBMC --mm pso Concurrency & Weak-Memory Verification Harness for
 * Gerbil v0.19.1 Lock-Free Packed-Waiter Completion (`src/std/sync/completion.ss`):
 *
 * Uses scalar globals + __CPROVER_atomic_begin/end + __CPROVER_fence
 * (no pointer dereference across threads, required by CBMC --mm pso soundness).
 *
 * State word layout (matching 61-bit fixnum `c.state`):
 *   bits [0..2] : tag (0=PENDING, 1=PUBLISHING, 2=VALUE, 3=ERROR, 4=ABANDONED)
 *   bit  3      : PARKED (8)
 *   bits [4..N] : gen (word >> 4)
 *
 * Verifies under Partial Store Order (PSO):
 *   1. Direct unlocked publish (`completion-try-post-gen!`) vs parking waiter:
 *      - Zero lost wakeups
 *      - Release-acquire value visibility (no torn/stale `val` under PSO store reordering)
 *   2. `completion-fast-reset!` generation increment vs stale `DirectReplyPeer`:
 *      - Zero ABA corruption
 *
 * Negative Mutants (MUST FAIL with CBMC exit code 10):
 *   -DMUTANT_WAIT_ON_UNLOCKED_PUB    : waiter sleeps on cv when PUBLISHING && !PARKED (lost wakeup)
 *   -DMUTANT_DROP_PARKED_RETRY       : direct publisher fails to retry CAS on PENDING|PARKED (lost wakeup)
 *   -DMUTANT_SKIP_GEN_INC            : fast-reset reuses gen -> stale reply hijacks RPC (ABA)
 *   -DMUTANT_DROP_RELEASE_STORE      : relaxed store of VALUE allows PSO reorder before val write
 *   -DMUTANT_SUPERVISOR_SKIP_PREPARE : external mx/cv waiter sleeps on cv without setting PARKED (lost wakeup)
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

#define TAG_MASK        7
#define PARKED_BIT      8
#define GEN_SHIFT       4
#define TAG_PENDING     0
#define TAG_PUBLISHING  1
#define TAG_VALUE       2
#define TAG_ABANDONED   4

static inline int make_word(int gen, int parked, int tag) {
  return (gen << GEN_SHIFT) | (parked ? PARKED_BIT : 0) | tag;
}
static inline int word_tag(int w)    { return w & TAG_MASK; }
static inline int word_parked(int w) { return (w & PARKED_BIT) != 0; }
static inline int word_gen(int w)    { return w >> GEN_SHIFT; }

/* Shared scalar globals */
static volatile int g_state = 0;
static volatile int g_val = 0;
static volatile int g_ready = 0;

/* Mutex + CV model */
static volatile int g_mx = 0;
static volatile int g_cv_gen = 0;

/* Result tracking */
static volatile int g_w_done = 0;
static volatile int g_w_val = 0;
static volatile int g_w_parked_missed = 0;
static volatile int g_p_done = 0;

static void mx_lock(void) {
  __CPROVER_atomic_begin();
  __CPROVER_assume(g_mx == 0);
  g_mx = 1;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static void mx_unlock(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  __CPROVER_atomic_begin();
  assert(g_mx == 1);
  g_mx = 0;
  __CPROVER_atomic_end();
}

static int state_cas_acqrel(int expected, int desired) {
  int prev;
  __CPROVER_fence("WWfence", "RWfence");
  __CPROVER_atomic_begin();
  prev = g_state;
  if (prev == expected) {
    g_state = desired;
  }
  __CPROVER_atomic_end();
  __CPROVER_fence("RRfence", "RWfence");
  return prev;
}

static int state_cas_seqcst(int expected, int desired) {
  int prev;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  __CPROVER_atomic_begin();
  prev = g_state;
  if (prev == expected) {
    g_state = desired;
  }
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return prev;
}

static int state_load_acq(void) {
  int v = g_state;
  __CPROVER_fence("RRfence", "RWfence");
  return v;
}

/* Direct zero-mutex fast publish (`completion-try-post-gen!`) */
static int completion_try_post_gen(int val, int expected_gen) {
  int exp0 = make_word(expected_gen, 0, TAG_PENDING);
  int pub0 = make_word(expected_gen, 0, TAG_PUBLISHING);
  int was_parked = 0;

  int prev = state_cas_acqrel(exp0, pub0);
  if (prev == exp0) {
    was_parked = 0;
  } else {
#ifdef MUTANT_DROP_PARKED_RETRY
    return 0;
#else
    int exp1 = make_word(expected_gen, 1, TAG_PENDING);
    if (prev == exp1) {
      int pub1 = make_word(expected_gen, 1, TAG_PUBLISHING);
      if (state_cas_acqrel(exp1, pub1) == exp1) {
        was_parked = 1;
      } else {
        return 0;
      }
    } else {
      return 0;
    }
#endif
  }

  /* Non-interruptible payload publish */
  g_val = val;
  g_ready = 1;
  int fin = make_word(expected_gen, was_parked, TAG_VALUE);
#ifdef MUTANT_DROP_RELEASE_STORE
  /* Bug: no WWfence/release barrier -> under PSO g_state=VALUE can become visible before g_val=42! */
  g_state = fin;
#else
  __CPROVER_fence("WWfence", "RWfence");
  g_state = fin;
#endif

  if (was_parked) {
    mx_lock();
    __CPROVER_atomic_begin();
    g_cv_gen = g_cv_gen + 1;
    __CPROVER_atomic_end();
    mx_unlock();
  }
  return 1;
}

static void waiter_finish_ok(int val) {
  assert(val == 42);
  g_w_val = val;
  __CPROVER_fence("WWfence", "RWfence");
  g_w_done = 1;
}

static void waiter_thread(void) {
  int w = state_load_acq();
  if (word_tag(w) == TAG_VALUE) {
    waiter_finish_ok(g_val);
    return;
  }

  mx_lock();
  w = state_load_acq();
  int t = word_tag(w);
  int pk = word_parked(w);

  if (t == TAG_VALUE) {
    int v = g_val;
    mx_unlock();
    waiter_finish_ok(v);
    return;
  }

  if (t == TAG_PUBLISHING) {
    if (!pk) {
#ifdef MUTANT_WAIT_ON_UNLOCKED_PUB
      /* Bug: sleeping on cv when unlocked publisher will never broadcast! */
      int snap = g_cv_gen;
      mx_unlock();
      __CPROVER_assume(g_p_done == 1);
      if (g_cv_gen == snap) {
        g_w_parked_missed = 1;
      }
      return;
#else
      /* Unlocked direct publisher finishes in 3 insns without mx */
      mx_unlock();
      __CPROVER_assume(word_tag(state_load_acq()) == TAG_VALUE);
      waiter_finish_ok(g_val);
      return;
#endif
    } else {
      int snap = g_cv_gen;
      mx_unlock();
      __CPROVER_assume(g_p_done == 1);
      if (g_cv_gen == snap) {
        g_w_parked_missed = 1;
      } else {
        w = state_load_acq();
        assert(word_tag(w) == TAG_VALUE);
        waiter_finish_ok(g_val);
      }
      return;
    }
  }

  if (t == TAG_PENDING && !pk) {
#ifndef MUTANT_SUPERVISOR_SKIP_PREPARE
    int desired = w | PARKED_BIT;
    if (state_cas_seqcst(w, desired) != w) {
      /* CAS failed: publisher won! Re-inspect without sleeping on unlocked pub */
      mx_unlock();
      __CPROVER_assume(word_tag(state_load_acq()) == TAG_VALUE);
      waiter_finish_ok(g_val);
      return;
    }
#endif
  }

  /* Now PARKED is set under mx; atomically enter cv-wait and release mx */
  int snap = g_cv_gen;
  mx_unlock();

  __CPROVER_assume(g_p_done == 1);
  if (g_cv_gen == snap) {
    g_w_parked_missed = 1;
  } else {
    w = state_load_acq();
    assert(word_tag(w) == TAG_VALUE);
    waiter_finish_ok(g_val);
  }
}

static void publisher_thread(void) {
  int ok = completion_try_post_gen(42, 0);
  (void)ok;
  g_p_done = 1;
}

int main(void) {
  /* Phase 1: Concurrent waiter + direct publisher under PSO */
  __CPROVER_ASYNC_1: waiter_thread();
  publisher_thread();

  __CPROVER_assume(g_w_done == 1 || g_w_parked_missed == 1);
  __CPROVER_fence("RRfence", "RWfence");

  /* Core invariants: zero lost wakeup + exact release-acquire value visibility */
  assert(g_w_parked_missed == 0);
  assert(g_w_done == 1);
  assert(g_w_val == 42);

  /* Phase 2: Fast-reset generation reuse vs stale DirectReplyPeer */
  int cur = state_load_acq();
#ifdef MUTANT_SKIP_GEN_INC
  int next_gen = word_gen(cur);
#else
  int next_gen = word_gen(cur) + 1;
#endif
  g_ready = 0;
  g_val = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  g_state = make_word(next_gen, 0, TAG_PENDING);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  /* Stale DirectReplyPeer carrying old gen=0 MUST fail CAS */
  int stale_ok = completion_try_post_gen(999, 0);
  assert(stale_ok == 0);

  /* Fresh gen=1 reply MUST succeed */
  int fresh_ok = completion_try_post_gen(77, next_gen);
  assert(fresh_ok == 1);
  assert(g_val == 77);

  return 0;
}
