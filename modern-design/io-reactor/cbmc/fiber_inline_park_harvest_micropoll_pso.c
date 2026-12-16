/*
 * CBMC 6.11 PSO model for protocol (runtime / runtime):
 * 1. Inline lock-free park (Fiber A) -> nowait harvest -> inline batch dispatch ->
 * direct oneshot jump (Fiber B), with slow_n > 0 direct-jump suppression and
 * try_oneshot_return decline rollback.
 * 2. Bounded P-core adaptive micro-poll in fiber_io_reactor_acquire_or_poll
 * with immediate early abort on stop / caller_done / global_pending releasing
 * driver_locked = 0, and SEQ_CST driver_sleeping = 1 Dekker on exhaustion.
 *
 * Verify:
 * cbmc --mm pso --unwind 10 dev/refactoring/modern-c/models/cbmc/fiber_inline_park_harvest_micropoll_pso.c
 * Negative mutants: -DMUTANT=1..8 (all 8 must fail!).
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

static uint64_t g_rstateA;
static uint32_t g_slotA;
static uint32_t g_slotB;
static uint32_t g_slowC;
static uint32_t g_ctx_lifo;
static int g_wakesA, g_wakesB, g_wakesC;
static int g_reclaimsA;
static int g_driver_locked;
static int g_driver_sleeping;
static int g_caller_done;
static int g_global_pending;
static int g_stop;
static int g_ev_ready;
static int g_woken_sleepers;

static uint64_t atomic_publish_waiter(uint64_t *sp) {
  uint64_t old;
  __CPROVER_atomic_begin();
  old = *sp;
  *sp = old | 1ULL;
  __CPROVER_atomic_end();
  fence_seq_cst();
  return old >> 1;
}

static int atomic_bump_and_clear(uint64_t *sp) {
  uint64_t old;
  __CPROVER_atomic_begin();
  old = *sp;
  *sp = (old + 2ULL) & ~1ULL;
  __CPROVER_atomic_end();
  fence_seq_cst();
  return (int)(old & 1ULL);
}

static uint32_t atomic_cas_u32(uint32_t *p, uint32_t exp, uint32_t des) {
  uint32_t prev;
  __CPROVER_atomic_begin();
  prev = *p;
  if (prev == exp) *p = des;
  __CPROVER_atomic_end();
  fence_seq_cst();
  return prev;
}

static int g_async1_done;

/* Test 1: Inline park (Fiber A) -> nowait harvest -> dispatch Fiber B -> direct jump */
static void test1_inline_park_harvest_direct_jump(void) {
  g_rstateA = 2ULL; /* gen=1, hw=0 */
  g_slotA = 0u;
  g_slotB = 2u; /* Peer B already parked */
  g_ctx_lifo = 0u;
  g_wakesA = 0; g_wakesB = 0; g_reclaimsA = 0;
  g_async1_done = 0;

  /* Concurrent kernel event arrives on fdA */
  __CPROVER_ASYNC_1: {
    int had = atomic_bump_and_clear(&g_rstateA);
    if (had) {
      uint32_t p = atomic_cas_u32(&g_slotA, 1u, 0u);
      if (p == 1u) {
        __CPROVER_atomic_begin();
        g_wakesA++;
        __CPROVER_atomic_end();
      }
    }
    fence_seq_cst();
    g_async1_done = 1;
  }

  /* Carrier 1 on sched-k: lock-free park Fiber A (seen_gen = 1) */
#if MUTANT == 3
  /* BUG: harvest peer B BEFORE installing/publishing Fiber A, skipping publish_waiter! */
  g_slotA = 1u;
  int committed = 1;
#else
  uint32_t prev = atomic_cas_u32(&g_slotA, 0u, 1u);
  assert(prev == 0u);
  uint64_t g = atomic_publish_waiter(&g_rstateA);
  int committed = 0;
  if (g == 1ULL) {
    committed = 1;
  } else {
    uint32_t c = atomic_cas_u32(&g_slotA, 1u, 0u);
    if (c == 1u) {
      g_reclaimsA++;
    } else {
      committed = 1;
    }
  }
#endif

  if (committed) {
    /* Inline nowait harvest catches ready peer B and direct-jumps */
    uint32_t pb = atomic_cas_u32(&g_slotB, 2u, 0u);
    if (pb == 2u) {
      g_wakesB++;
    }
  }
  __CPROVER_assume(g_async1_done == 1);
  /* Subsequent kernel event if first arrived before publish */
  if (g_slotA == 1u && (g_rstateA & 1ULL) != 0ULL) {
    int had2 = atomic_bump_and_clear(&g_rstateA);
    if (had2 && atomic_cas_u32(&g_slotA, 1u, 0u) == 1u) {
      __CPROVER_atomic_begin();
      g_wakesA++;
      __CPROVER_atomic_end();
    }
  }

  assert(g_wakesA + g_reclaimsA == 1);
  if (committed) assert(g_wakesB == 1);
}

/* Test 2: Inline harvest with slow_n > 0 MUST return 10 + slow_n (never direct-jump!) */
static void test2_inline_harvest_slow_not_skipped(void) {
  g_slotB = 2u;
  g_slowC = 3u;
  g_ctx_lifo = 0u;
  g_wakesB = 0; g_wakesC = 0;

  int slow_n = 0;
  int woken = 0;
  /* Event 0: fast B */
  if (atomic_cas_u32(&g_slotB, 2u, 0u) == 2u) {
    g_ctx_lifo = 2u;
    woken++;
  }
  /* Event 1: slow C */
  if (g_slowC != 0u) {
    slow_n++;
  }

  int rc = 1;
#if MUTANT == 1
  /* BUG: direct-jump even when slow_n > 0, dropping slow C! */
  if (woken >= 1 && g_ctx_lifo == 2u) {
    g_ctx_lifo = 0u;
    g_wakesB++;
    rc = 99; /* jumped */
  }
#else
  if (slow_n > 0) {
    rc = 10 + slow_n;
  } else if (woken >= 1 && g_ctx_lifo == 2u) {
    g_ctx_lifo = 0u;
    g_wakesB++;
    rc = 99;
  }
#endif

  if (rc >= 11) {
    /* Scheme slow-event drain loop */
    int cnt = rc - 10;
    assert(cnt == 1);
    if (g_slowC != 0u) {
      g_slowC = 0u;
      g_wakesC++;
    }
    if (g_ctx_lifo == 2u) {
      g_ctx_lifo = 0u;
      g_wakesB++;
    }
  }
  assert(g_wakesB == 1);
  assert(g_wakesC == 1);
}

/* Test 3: try_oneshot_return decline rollback conserves woken peerB in ctx.lifo */
static void test3_oneshot_decline_rollback(void) {
  g_ctx_lifo = 2u;
  g_wakesB = 0;
  int accept = nondet_int() ? 1 : 0;

  uint32_t next_fk = g_ctx_lifo;
  g_ctx_lifo = 0u;
  if (accept) {
    g_wakesB++;
  } else {
#if MUTANT == 2
    /* BUG: forget to restore g_ctx_lifo on decline! */
#else
    g_ctx_lifo = next_fk;
#endif
  }

  /* Caller (%sched-switch-next!) pops ctx.lifo if non-empty */
  if (g_ctx_lifo == 2u) {
    g_ctx_lifo = 0u;
    g_wakesB++;
  }
  assert(g_wakesB == 1);
  assert(g_ctx_lifo == 0u);
}

/* Test 4: Adaptive micro-poll gating, surplus wake, hit/abort lease release */
static void test4_micropoll_gating_and_abort(void) {
  int rt_idle = nondet_int() ? 1 : 0;
  int is_ecore = nondet_int() ? 1 : 0;
  int num_workers = nondet_int() ? 12 : 1;
#if MUTANT == 6
  int allow_spin = 1; /* BUG: spins on E-core / idle / w=1! */
#else
  int allow_spin = (!rt_idle && !is_ecore && num_workers >= 2) ? 1 : 0;
#endif
  if (rt_idle || is_ecore || num_workers <= 1) {
    assert(allow_spin == 0);
  }

  /* Test surplus wake when empty carrier harvests 3 fibers */
  int woken = 3;
#if MUTANT == 7
  g_woken_sleepers = 0; /* BUG: fails to wake surplus peers! */
#else
  g_woken_sleepers = (woken > 1) ? (woken >> 1) : 0;
#endif
  assert(g_woken_sleepers >= 1 && g_woken_sleepers <= woken - 1);

  /* Acquire shard lease and run bounded micro-poll with hit or early abort */
  g_driver_locked = 1;
  g_driver_sleeping = 0;
  g_caller_done = nondet_int() ? 1 : 0;
  g_global_pending = nondet_int() ? 1 : 0;
  g_stop = 0;
  g_ev_ready = nondet_int() ? 1 : 0;

  int max_polls = allow_spin ? 2 : 1;
  int rc = 0;
  for (int p = 0; p < max_polls; p++) {
    if (g_ev_ready) {
#if MUTANT == 8
      /* BUG: leak driver_locked = 1 on micro-poll hit! */
#else
      __CPROVER_atomic_begin();
      g_driver_locked = 0;
      __CPROVER_atomic_end();
      fence_seq_cst();
#endif
      rc = 1;
      break;
    }
    if (p + 1 < max_polls) {
      if (g_stop || g_caller_done || g_global_pending > 0) {
#if MUTANT == 4
        /* BUG: leak driver_locked = 1 on early abort! */
#else
        __CPROVER_atomic_begin();
        g_driver_locked = 0;
        __CPROVER_atomic_end();
        fence_seq_cst();
#endif
        rc = 0;
        break;
      }
    } else {
      __CPROVER_atomic_begin();
      g_driver_sleeping = 1;
      __CPROVER_atomic_end();
      fence_seq_cst();
      rc = -1;
    }
  }
  if (rc >= 0) {
    assert(g_driver_locked == 0 && g_driver_sleeping == 0);
  } else {
    assert(g_driver_locked == 1 && g_driver_sleeping == 1);
  }
}

/* Test 5: Exhausted micro-poll -> driver_sleeping = 1 (SEQ_CST) vs concurrent wake under PSO */
static int g_work_posted;
static int g_kicked;
static int g_saw_work;
static int g_t1_done, g_t2_done;

static void test5_dekker_pso_joined(void) {
  g_driver_sleeping = 0;
  g_work_posted = 0;
  g_kicked = 0;
  g_saw_work = 0;
  g_t1_done = 0;
  g_t2_done = 0;

  __CPROVER_ASYNC_3: {
    g_work_posted = 1;
    fence_seq_cst();
    if (g_driver_sleeping == 1) {
      g_kicked = 1;
    }
    fence_seq_cst();
    g_t2_done = 1;
  }

  g_driver_sleeping = 1;
#if MUTANT == 5
  /* BUG: missing SEQ_CST fence allows store buffer reordering under PSO! */
#else
  fence_seq_cst();
#endif
  if (g_work_posted) {
    g_saw_work = 1;
  }
  fence_seq_cst();
  g_t1_done = 1;

  __CPROVER_assume(g_t1_done == 1 && g_t2_done == 1);
  assert(g_saw_work == 1 || g_kicked == 1);
}

int main(void) {
  test1_inline_park_harvest_direct_jump();
  test2_inline_harvest_slow_not_skipped();
  test3_oneshot_decline_rollback();
  test4_micropoll_gating_and_abort();
  test5_dekker_pso_joined();
  return 0;
}
