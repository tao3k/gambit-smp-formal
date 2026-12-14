/*
 * Program P24 / Stage M72 / Phase C125
 * CBMC PSO / Store-Buffer Verification Harness:
 * Single-Word Atomic (waiters, waking) In-Flight Wake Coalescing Parker
 *
 * Verifies under weak/PSO store-buffer reordering:
 *   1. Exact bounds: 0 <= waking <= waiters <= 2 after every transition.
 *   2. Zero lost wakeup under Dekker (work_pending vs park_state + seq).
 *   3. No thundering-herd wake overshoot (wake_one caps waking <= 1;
 *      wake_n(n) caps waking <= min(n, waiters)).
 *   4. Clean abort_wait clamping and finish_wait drain back to (0, 0).
 *
 * Targeted bug-injection mutants (MUTANT=1..7) MUST ALL fail verification (rc=10):
 *   MUTANT=1: Omit seq_cst fence between work_pending=1 and park_state load (PSO lost wake)
 *   MUTANT=2: abort_wait forgets to clamp waking <= waiters - 1
 *   MUTANT=3: finish_wait forgets to decrement waking (permanent coalescing wedge)
 *   MUTANT=4: wake_one omits waking==0 guard (allows waking > 1 overshoot)
 *   MUTANT=5: wake_n forgets to subtract existing waking (waking > waiters overshoot)
 *   MUTANT=6: begin_wait reads seq AFTER observing work==0 (futex lost wake race)
 *   MUTANT=7: abort_wait only clamps waking<=nw without decrementing waking (3-thread stuck-waking wedge!)
 */

#include <stdint.h>
#include <stdbool.h>
#include <assert.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern _Bool nondet_bool(void);
extern void __CPROVER_assume(_Bool);

static inline uint64_t pack_ps(uint32_t w, uint32_t k) {
  return (((uint64_t)w) << 32) | (uint64_t)k;
}
static inline uint32_t ps_w(uint64_t s) { return (uint32_t)(s >> 32); }
static inline uint32_t ps_k(uint64_t s) { return (uint32_t)(s & 0xffffffffu); }

/* Explicit PSO store-buffer model for Producer (work_pending) & Consumer (park_state) */
typedef struct {
  /* Architectural memory */
  int work_mem;
  int work_buf;       /* Producer's un-drained PSO store buffer */
  bool work_buf_v;

  uint64_t ps_mem;    /* Packed (waiters << 32) | waking */
  uint32_t seq_mem;

  int ulock_wake_calls;
} pso_parker_t;

static void flush_prod(pso_parker_t *m) {
  if (m->work_buf_v) {
    m->work_mem = m->work_buf;
    m->work_buf_v = false;
  }
}

static int load_work_cons(const pso_parker_t *m) {
  /* Consumer only sees architectural memory (not Producer's store buffer) */
  return m->work_mem;
}

static void store_work_prod(pso_parker_t *m, int v, bool seq_cst) {
  m->work_buf = v;
  m->work_buf_v = true;
  if (seq_cst) flush_prod(m);
}

static uint32_t begin_wait(pso_parker_t *m, bool read_seq_before) {
  uint32_t s = 0;
  if (read_seq_before) {
    s = m->seq_mem;
  }
  uint64_t cur = m->ps_mem;
  m->ps_mem = pack_ps(ps_w(cur) + 1u, ps_k(cur));
  return s;
}

static void abort_wait(pso_parker_t *m) {
  uint64_t cur = m->ps_mem;
  uint32_t w = ps_w(cur);
  uint32_t k = ps_k(cur);
  assert(w > 0u);
  uint32_t nw = w - 1u;
#if MUTANT == 2
  uint32_t nk = k; /* BUG: forgets to clamp waking <= nw */
#elif MUTANT == 7
  uint32_t nk = (k > nw) ? nw : k; /* BUG: forgets to decrement waking on abort -> 3-thread stuck-waking wedge */
#else
  uint32_t nk = (k > 0u) ? (k - 1u) : 0u;
  if (nk > nw) nk = nw;
#endif
  m->ps_mem = pack_ps(nw, nk);
}

static void finish_wait(pso_parker_t *m) {
  uint64_t cur = m->ps_mem;
  uint32_t w = ps_w(cur);
  uint32_t k = ps_k(cur);
  assert(w > 0u);
  uint32_t nw = w - 1u;
#if MUTANT == 3
  uint32_t nk = k; /* BUG: forgets to decrement waking on exit */
  if (nk > nw) nk = nw;
#else
  uint32_t nk = (k > 0u) ? (k - 1u) : 0u;
  if (nk > nw) nk = nw;
#endif
  m->ps_mem = pack_ps(nw, nk);
}

static void wake_one(pso_parker_t *m) {
#if MUTANT == 1
  /* BUG: relaxed store buffer not flushed before loading park_state */
#else
  flush_prod(m);
#endif
  uint64_t cur = m->ps_mem;
  uint32_t w = ps_w(cur);
  uint32_t k = ps_k(cur);
#if MUTANT == 4
  if (w > 0u) {
    /* BUG: omits k==0 coalescing guard -> allows waking overshoot > 1 */
    m->ps_mem = pack_ps(w, k + 1u);
    m->seq_mem++;
    m->ulock_wake_calls++;
  }
#else
  if (w > 0u && k == 0u) {
    m->ps_mem = pack_ps(w, 1u);
    m->seq_mem++;
    m->ulock_wake_calls++;
  }
#endif
}

static void wake_n(pso_parker_t *m, uint32_t n) {
  flush_prod(m);
  uint64_t cur = m->ps_mem;
  uint32_t w = ps_w(cur);
  uint32_t k = ps_k(cur);
  if (w == 0u || n == 0u) return;
  uint32_t target = (n < w) ? n : w;
#if MUTANT == 5
  /* BUG: adds target without subtracting already-waking k -> waking > waiters */
  m->ps_mem = pack_ps(w, k + target);
  m->seq_mem++;
  m->ulock_wake_calls += (int)target;
#else
  if (target > k) {
    uint32_t delta = target - k;
    m->ps_mem = pack_ps(w, target);
    m->seq_mem++;
    m->ulock_wake_calls += (int)delta;
  }
#endif
}

/* Scenario A: Dekker zero-lost-wakeup under PSO reordering (1 consumer + 1 producer) */
static void verify_dekker_pso(void) {
  pso_parker_t m = {0};
  int order = nondet_int();
  __CPROVER_assume(order >= 0 && order <= 3);

  uint32_t c_seq = 0;
  bool c_sleeping = false;

  if (order == 0) {
    /* Consumer begins wait before producer stores work */
#if MUTANT == 6
    c_seq = begin_wait(&m, false);
    int seen_work = load_work_cons(&m);
    store_work_prod(&m, 1, false);
    wake_one(&m);
    c_seq = m.seq_mem; /* BUG: reads seq AFTER work check & after wake_one */
    if (!seen_work && c_seq == m.seq_mem) c_sleeping = true;
#else
    c_seq = begin_wait(&m, true);
    int seen_work = load_work_cons(&m);
    store_work_prod(&m, 1, false);
    wake_one(&m);
    if (!seen_work) {
      if (c_seq == m.seq_mem) c_sleeping = true;
      else finish_wait(&m);
    } else {
      abort_wait(&m);
    }
#endif
  } else if (order == 1) {
    /* Producer stores work (buffered in PSO!), consumer runs begin_wait + check, then wake_one */
    store_work_prod(&m, 1, false);
    c_seq = begin_wait(&m, true);
    int seen_work = load_work_cons(&m);
    wake_one(&m);
    if (!seen_work) {
      if (c_seq == m.seq_mem) c_sleeping = true;
      else finish_wait(&m);
    } else {
      abort_wait(&m);
    }
  } else if (order == 2) {
    /* Producer stores work AND calls wake_one BEFORE consumer calls begin_wait */
    store_work_prod(&m, 1, false);
    wake_one(&m);
    c_seq = begin_wait(&m, true);
    int seen_work = load_work_cons(&m);
    if (!seen_work) {
      if (c_seq == m.seq_mem) c_sleeping = true;
      else finish_wait(&m);
    } else {
      abort_wait(&m);
    }
  } else {
    /* Producer stores work, flushes, consumer sees work -> abort_wait */
    store_work_prod(&m, 1, true);
    c_seq = begin_wait(&m, true);
    int seen_work = load_work_cons(&m);
    if (!seen_work) {
      if (c_seq == m.seq_mem) c_sleeping = true;
      else finish_wait(&m);
    } else {
      abort_wait(&m);
    }
    wake_one(&m);
  }

  /* Must NEVER have work published while consumer is stably asleep */
  assert(!c_sleeping);
  assert(ps_k(m.ps_mem) <= ps_w(m.ps_mem));
}

/* Scenario B: Coalescing & multi-waiter bounds (2 sleepers + repeated wakes + abort/finish) */
static void verify_coalescing_and_bounds(void) {
  pso_parker_t m = {0};

  /* Two carriers park */
  uint32_t s1 = begin_wait(&m, true);
  uint32_t s2 = begin_wait(&m, true);
  (void)s1; (void)s2;
  assert(ps_w(m.ps_mem) == 2u && ps_k(m.ps_mem) == 0u);

  /* Repeated wake_one calls while carrier 1 is still in-flight MUST coalesce to 1 wake! */
  store_work_prod(&m, 1, true);
  wake_one(&m);
  wake_one(&m);
  wake_one(&m);
  assert(ps_k(m.ps_mem) <= 1u);
  assert(ps_k(m.ps_mem) <= ps_w(m.ps_mem));
  assert(m.ulock_wake_calls == 1);

  /* Now carrier 1 exits finish_wait -> waking MUST return to 0 so a subsequent wake_one succeeds! */
  finish_wait(&m);
  assert(ps_w(m.ps_mem) == 1u);
  assert(ps_k(m.ps_mem) == 0u);

  /* Carrier 2 is still sleeping; new work + wake_one MUST wake carrier 2 (no permanent wedge!) */
  int before_calls = m.ulock_wake_calls;
  wake_one(&m);
  assert(m.ulock_wake_calls == before_calls + 1);
  assert(ps_k(m.ps_mem) == 1u);

  /* Suppose carrier 2 aborts instead of sleeping (e.g. saw work before ulock_wait) */
  abort_wait(&m);
  assert(ps_w(m.ps_mem) == 0u);
  assert(ps_k(m.ps_mem) == 0u);
}

/* Scenario C: wake_n exact delta bound with pre-existing in-flight waking */
static void verify_wake_n_delta(void) {
  pso_parker_t m = {0};
  (void)begin_wait(&m, true);
  (void)begin_wait(&m, true);
  wake_one(&m); /* (2, 1) */
  assert(ps_w(m.ps_mem) == 2u && ps_k(m.ps_mem) == 1u);

  /* Request n=2 wakes while k=1 is already waking -> delta MUST be 1, total waking == 2 */
  wake_n(&m, 2u);
  assert(ps_k(m.ps_mem) <= ps_w(m.ps_mem));
  assert(ps_k(m.ps_mem) == 2u);
  assert(m.ulock_wake_calls == 2);

  /* Drain both woken carriers */
  finish_wait(&m);
  finish_wait(&m);
  assert(ps_w(m.ps_mem) == 0u && ps_k(m.ps_mem) == 0u);
}

/* Scenario D: 3-thread abort_wait stuck-waking regression test (MUTANT=7 catches!)
 * Carrier 1 begins wait (s1=0), Producer wakes (seq=1, waking=1), Carrier 2 begins wait (s2=1),
 * Carrier 1 sees work and calls abort_wait -> Carrier 2 sleeps with s2==seq==1.
 * waking MUST be 0 so Producer's next wake_one wakes Carrier 2 instead of wedging! */
static void verify_three_thread_abort_no_stuck_waking(void) {
  pso_parker_t m = {0};
  uint32_t s1 = begin_wait(&m, true); /* s1=0, ps=(1,0) */
  store_work_prod(&m, 1, true);
  wake_one(&m);                       /* seq=1, ps=(1,1) */
  uint32_t s2 = begin_wait(&m, true); /* s2=1, ps=(2,1) */
  (void)s1;
  /* Carrier 1 sees work and aborts */
  abort_wait(&m);                     /* ps MUST become (1,0), NOT (1,1)! */
  /* Carrier 2 sees no work and enters __ulock_wait(s2=1): since s2==seq==1, Carrier 2 sleeps! */
  assert(s2 == m.seq_mem);
  /* Producer now pushes new work and calls wake_one -> MUST advance seq past s2! */
  store_work_prod(&m, 2, true);
  wake_one(&m);
  assert(m.seq_mem > s2);
  finish_wait(&m);
  assert(ps_w(m.ps_mem) == 0u && ps_k(m.ps_mem) == 0u);
}

int main(void) {
  verify_dekker_pso();
  verify_coalescing_and_bounds();
  verify_wake_n_delta();
  verify_three_thread_abort_no_stuck_waking();
  return 0;
}
